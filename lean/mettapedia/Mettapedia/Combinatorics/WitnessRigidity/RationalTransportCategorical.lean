import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportReduction

/-!
# Zero common price and categorical mismatch prices single out every pinned pair
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
open Finset
open scoped Classical
open JointTest TreeTransport UniformTransport

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
variable {u : I × X × Y → ℝ} {w : X ⊕ Y → ℝ}
variable {p : X → ℝ} {q : Y → ℝ}
def tariffs (f : I → X ⊕ Y → X ⊕ Y) (i : I) :=
  miss (fun x => f i (.inl x)) (fun y => f i (.inr y))

theorem free (hp : Law p) (hq : Law q) : value p q 0 = 0 := by
  obtain ⟨π,_,h⟩ := attained hp hq 0
  simp [← h,cost,mean,Function.uncurry]

theorem categorical (hp : Law p) (hq : Law q) (f : I → X ⊕ Y → X ⊕ Y) :
    0 ≤ gain 0 (tariffs f) p q ↔ AgreesOn f p q := by
  have hn (i : I) (_ : i ∈ univ) : 0 ≤ value p q (tariffs f i) :=
    value_nn hp hq fun x y => (unit_miss _ _ x y).1
  rw [gain,free hp hq,sub_nonneg]
  constructor
  · intro h i
    exact (value_zero hp hq).mp (le_antisymm ((single_le_sum hn (mem_univ i)).trans h)
      (hn i (mem_univ i)))
  intro h
  exact le_of_eq (sum_eq_zero fun i _ => (value_zero hp hq).mpr (h i))

theorem exact_zero (hp : Law p) (hq : Law q) {f : I → X ⊕ Y → X ⊕ Y}
    (h : AgreesOn f p q) : gain 0 (tariffs f) p q = 0 := by
  have he : ∑ i, value p q (tariffs f i) = 0 := sum_eq_zero fun i _ =>
    (value_zero hp hq).mpr (h i)
  rw [gain,free hp hq,he,sub_zero]

theorem single_out (hp : Law p) (hq : Law q) (h : Pinned I p q) :
    ∃ f : I → X ⊕ Y → X ⊕ Y, ∀ r s, Law r → Law s →
      (gain 0 (tariffs f) p q ≤ gain 0 (tariffs f) r s ↔ r = p ∧ s = q) := by
  obtain ⟨f,hf,hu⟩ := h
  refine ⟨f,fun r s hr hs => ?_⟩
  rw [exact_zero hp hq hf,categorical hr hs]
  exact ⟨hu r s hr hs,by rintro ⟨rfl,rfl⟩; exact hf⟩

end Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
