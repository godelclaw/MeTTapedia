import MettapediaFourColor.AngleCircleCross
import MettapediaFourColor.StraightAnglePalette

/-!
# One common choice and the three possible readings of a ring
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Port Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Station Ternary EvenWheelBoundaryReading
set_option backward.isDefEq.respectTransparency false

def thinAt (x : Word) (n : ℕ) :=
  decide ((7 ≤ x.1 → tops (n := n) (rowOf x) = 0) ∧
    (x.1 ≤ 6 → x.1 ≤ 3 + tops (n := n) (rowOf x)))

def tiledAt (x : Word) (n : ℕ) :=
  decide ((x.1 = 5 → ∃ j : Index 0, ∀ i, rowOf x i = 5 ↔ i = j ∨ i = j + 1) ∧
    (x.1 ≠ 5 → ∀ i : Index n, rowOf x i = 5 ∨ rowOf x (i+1) = 5))

theorem thin_of_test (x : Word) (h : thinAt x (x.1 - 5)) : Thin x := by
  intro n hn
  rw [thinAt,decide_eq_true_eq,show x.1 - 5 = n by omega] at h
  exact h

theorem tiled_of_test (x : Word) (h : tiledAt x (x.1 - 5)) : Tiled x := by
  rw [tiledAt,decide_eq_true_eq] at h
  refine ⟨h.1,fun e n hn => ?_⟩
  rw [show x.1 - 5 = n by omega] at h
  exact h.2 e

/-- Only the reading at the source and a bit at the unordered
pair of endpoints are retained. The bit need not be determined
by either endpoint in isolation. -/
structure Rule where
  kind : ℕ → ℕ
  edge : ℕ → ℕ → Bool

variable (p : Rule)

def Rule.bit (x y : ℕ) : F2 := if p.edge (min x y) (max x y) then 1 else 0

theorem Rule.symmetric (x y : ℕ) : p.bit y x = p.bit x y := by
  rw [Rule.bit,Rule.bit,min_comm,max_comm]

def mode (k : ℕ) : Repair :=
  if k = 1 then .thin else if k = 2 then .tiled else .marks

/-- The scan in the geometric consumer goes backwards. The same
rim edges are tested with the arguments in their original order. -/
def reverseRing (B : Book) : Ring := ⟨B,behind,fun a b => links travel B b a⟩

def takeBits : Readout (List F2) := ⟨[],fun a b t => p.bit a b :: t⟩

noncomputable def closed (B : Book) (a : ℕ) :=
  (rings (reverseRing B) (takeBits p) a (widthAt a)).all
    fun t => decide (EdgeTurn.run t = 0)

noncomputable def purpose (B : Book) (a : ℕ) :=
  let w := decode (top a)
  if p.kind a = 1 then thinAt w (w.1-5)
  else if p.kind a = 2 then tiledAt w (w.1-5)
  else closed p B a

noncomputable def serves (B : Book) (a : ℕ) :=
  let ys := kept B a
  ys.isEmpty || ((p.kind (ahead a) == p.kind a) &&
    ys.all (fun b => p.kind b == p.kind a) && purpose p B a)

theorem serves_at {B : Book} {a b : ℕ} (h : serves p B a) (e : b ∈ kept B a) :
    p.kind (ahead a) = p.kind a ∧ p.kind b = p.kind a ∧ purpose p B a := by
  simp only [serves,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with d | ⟨⟨t,s⟩,r⟩
  · cases f : kept B a <;> simp [f] at d e
  · exact ⟨t,beq_iff_eq.mp (List.all_eq_true.mp s b e),r⟩

end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
