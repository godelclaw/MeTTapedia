import MettapediaFourColor.AngleCircleMove

/-!
# Closed walks with simultaneous constraints on spokes and rim edges
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Port Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Station Ternary EvenWheelBoundaryReading
set_option backward.isDefEq.respectTransparency false

/-- The order on the rim may follow the local rotation or its
inverse. At each step we insist on the *same* neighbour as both
the end of a spoke and the third corner of an incident face. -/
structure Ring where
  book : Book
  turn : ℕ → ℕ
  join : ℕ → ℕ → Bool

def links (g : Moves) (D : Book) (a b : ℕ) :=
  (kept D (g.back a)).contains (g.go b)

variable {T : Type}

structure Readout (T : Type) where
  empty : T
  push : ℕ → ℕ → T → T

variable (R : Ring) (P : Readout T)

def chain (start a last : ℕ) : ℕ → List T
  | 0 => if R.join last start then [P.empty] else []
  | n+1 => (kept R.book a).flatMap fun b =>
    if R.join last b then
      (chain start (R.turn a) b n).map (P.push a b)
    else []

def rings (a d : ℕ) :=
  (kept R.book a).flatMap fun b =>
    (chain R P b (R.turn a) b (d-1)).map (P.push a b)

structure Formed (a b : ℤ → ℕ) (d : ℕ) : Prop where
  spoke : ∀ i, b i ∈ kept R.book (a i)
  advance : ∀ i, R.turn (a i) = a (i+1)
  rim : ∀ i, R.join (b i) (b (i+1)) = true
  endAt : b d = b 0

def follow (a b : ℤ → ℕ) (i : ℤ) : ℕ → T
  | 0 => P.empty
  | n+1 => P.push (a i) (b i) (follow a b (i+1) n)

variable {R} {a b : ℤ → ℕ} {d : ℕ}

theorem Formed.tail (h : Formed R a b d) (i : ℤ) (n : ℕ) (e : i + n + 1 = (d : ℤ)) :
    follow P a b (i+1) n ∈ chain R P (b 0) (a (i+1)) (b i) n := by
  induction n generalizing i with
  | zero =>
    have j := h.rim i
    rw [show i+1 = (d:ℤ) by omega,h.endAt] at j
    simp [follow,chain,j]
  | succ n ih =>
    rw [follow,chain]
    refine List.mem_flatMap.mpr ⟨_,h.spoke (i+1),?_⟩
    simp only [h.rim i,↓reduceIte,h.advance]
    exact List.mem_map.mpr ⟨_,ih (i+1) (by omega),rfl⟩

theorem Formed.complete (h : Formed R a b d) (pos : 0 < d) :
    follow P a b 0 d ∈ rings R P (a 0) d := by
  cases d with
  | zero => omega
  | succ d =>
    rw [follow,rings]
    refine List.mem_flatMap.mpr ⟨_,h.spoke 0,?_⟩
    rw [h.advance,Nat.add_sub_cancel]
    exact List.mem_map.mpr ⟨_,h.tail P 0 d (by omega),rfl⟩

end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
