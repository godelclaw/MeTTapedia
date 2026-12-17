import MettapediaFourColor.LocalMirrorSpan
import MettapediaFourColor.LocalMirrorPattern

/-!
# The two-spine graphs

There are 2m+3 ring vertices and two paths with m vertices each.
The front and back contacts and the two long tips specify the
entire graph. A single cyclic translate of the seam word is chosen
for both paths. Reading any proper colouring in the other direction
recovers the two reflection constraints.
-/
namespace FourColor.Augment.Local.Mirror
open SimpleGraph

abbrev V (m : ℕ) := Fin (2*m+3) ⊕ Bool × Fin m

def rim (m : ℕ) (x : ℤ) : V m :=
  Sum.inl ⟨(x % span m).toNat,by
    have := Int.emod_lt_of_pos x (show 0 < span m by unfold span; omega)
    unfold span at *; omega⟩

def pole (d : ℤ) (b : Bool) : ℤ := if b then d else 0

def rail {m : ℕ} (b : Bool) (j : Fin m) : V m := Sum.inr (b,j)

def sees (m s j z : ℤ) :=
  z = s+j+2 ∨ z = s+j+3 ∨ z = s-j ∨ z = s-j+1 ∨ j = m-1 ∧ z = s+m+3

inductive Bar (m : ℕ) (d : ℤ) : V m → V m → Prop where
  | cycle (i : ℤ) : Bar m d (rim m i) (rim m (i + 1))
  | path (b : Bool) (i j : Fin m) (h : i.val + 1 = j.val) :
      Bar m d (rail b i) (rail b j)
  | side (b : Bool) (i : Fin m) (z : ℤ) (h : sees m (pole d b) i.val z) :
      Bar m d (rail b i) (rim m z)

def graph (m : ℕ) (d : ℤ) := SimpleGraph.fromRel (Bar m d)

variable {m : ℕ} {a d : ℤ}

def paint (m : ℕ) (d a : ℤ) : V m → Colour
  | .inl x => seam m (a+x.val)
  | .inr (b,j) => spine m (a + pole d b) j.val

theorem paint_rim (hm : 4 ≤ m) (i : ℤ) :
    paint m d a (rim m i) = seam m (a + i) := by
  apply (seam_ok (m := m) (by omega)).wrap
  apply Int.ModEq.add_left
  dsimp only
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by unfold span; omega : span m ≠ 0))]
  exact Int.emod_emod _ _

theorem safe (hm : 4 ≤ m) (even : (m : ℤ) % 2 = 0)
    (ad : ∀ b, Angle m (a + pole d b))
    {i j : V m} (e : Bar m d i j) : paint m d a i ≠ paint m d a j := by
  cases e with
  | cycle i =>
    rw [paint_rim hm,paint_rim hm,← add_assoc]
    exact (seam_ok (by omega)).apart _
  | path b i j h =>
    change spine m (a + pole d b) i.val ≠ spine m (a + pole d b) j.val
    rw [show (j.val:ℤ) = i.val+1 by omega]
    exact stripe_ok _ _ _
  | side b i z h =>
    rw [paint_rim hm]
    apply touches (by omega) even (ad b) (j := i.val) (by omega) (by omega)
    unfold sees at h
    omega

def origin (m : ℕ) (d : ℤ) : ℤ := if d%2 = 0 then -1 else (m : ℤ)-d

theorem both_angles (even : (m : ℤ) % 2 = 0) (lo : 3 ≤ d) (hi : d ≤ (m : ℤ) - 2) :
    ∀ b, Angle m (origin m d + pole d b) := by
  intro b
  cases b <;> simp only [pole,origin,Angle,Bool.false_eq_true,ite_true,ite_false] <;>
    split <;> omega

/-- Executable formula at every vertex, including both ends. -/
def solution (even : (m : ℤ) % 2 = 0) (lo : 3 ≤ d) (hi : d ≤ (m : ℤ) - 2) :
    (graph m d).Coloring Colour :=
  SimpleGraph.Coloring.mk (paint m d (origin m d)) (by
    intro i j e
    have q := both_angles even lo hi
    rcases ((fromRel_adj _ _ _).mp e).2 with h|h
    · exact safe (by omega) even q h
    exact (safe (by omega) even q h).symm)

end FourColor.Augment.Local.Mirror
