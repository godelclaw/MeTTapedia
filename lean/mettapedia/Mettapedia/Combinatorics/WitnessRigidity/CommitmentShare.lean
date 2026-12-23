import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportLayers

/-!
# Sharing a unit price equally among observers that report a mismatch
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Commitment
open Finset JointTest TreeTransport UniformTransport ForestTransport RationalTransport
open scoped Classical
variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
variable {p : X → ℝ} {q : Y → ℝ} {f : I → X ⊕ Y → X ⊕ Y}
def count (f : I → X ⊕ Y → X ⊕ Y) (x : X) (y : Y) := ∑ i, tariffs f i x y

def share (f : I → X ⊕ Y → X ⊕ Y) (i : I) (x : X) (y : Y) :=
  tariffs f i x y / count f x y

omit [Fintype X] [Fintype Y] [Fintype I] in
theorem basic (f : I → X ⊕ Y → X ⊕ Y) (i : I) : UnitPrice (tariffs f i) :=
  unit_miss _ _

omit [Fintype X] [Fintype Y] in
theorem share_count (f : I → X ⊕ Y → X ⊕ Y) (i : I) (x : X) (y : Y) :
    tariffs f i x y ≤ count f x y :=
  single_le_sum (f := fun j => tariffs f j x y) (fun j _ => (basic f j x y).1) (mem_univ i)

omit [Fintype X] [Fintype Y] in
theorem share_unit (f : I → X ⊕ Y → X ⊕ Y) (i : I) : UnitPrice (share f i) := by
  intro x y
  have hn := (basic f i x y).1
  have h := share_count f i x y
  rcases (hn.trans h).eq_or_lt with he|he
  · simp [share,← he]
  exact ⟨div_nonneg hn he.le,(div_le_one he).mpr h⟩

omit [Fintype X] [Fintype Y] in
theorem count_max (f : I → X ⊕ Y → X ⊕ Y) (x : X) (y : Y) :
    count f x y ≤ Fintype.card I := by
  simpa [count] using sum_le_sum (s := univ) (fun i _ => (basic f i x y).2)

omit [Fintype X] [Fintype Y] in
theorem priced (f : I → X ⊕ Y → X ⊕ Y) (i : I) (x : X) (y : Y) :
    tariffs f i x y ≤ Fintype.card I * share f i x y := by
  have hn := (basic f i x y).1
  have h := share_count f i x y
  rcases (hn.trans h).eq_or_lt with he|he
  · rw [share,← he,div_zero,mul_zero]
    exact h.trans_eq he.symm
  have hk := mul_le_mul_of_nonneg_right (count_max f x y) (share_unit f i x y).1
  apply le_trans _ hk
  rw [share,mul_div_cancel₀ _ he.ne']

end Mettapedia.Combinatorics.WitnessRigidity.Commitment
