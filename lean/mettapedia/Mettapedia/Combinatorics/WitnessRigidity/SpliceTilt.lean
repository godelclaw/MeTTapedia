import Mettapedia.Combinatorics.WitnessRigidity.SplicePoint

/-!
# Completing a local weight to unit mass by a signed correction
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
open Finset CrossRead SkipLaw
open scoped Classical

noncomputable section

open PercentRead CrossMass

variable {I : Type*} [Fintype I] {U : Bits I → Finset I} {T : I → Bits I → ℝ}
variable {m : Bits I → ℝ} {S : Finset I} {i j : I} {x y : Bits I}

/-- A tested site carries its original factor on the current answer.
Add the missing mass at a fixed symbol, even when it is negative. -/
def adjusted (T : I → Bits I → ℝ) (S : Finset I) (x : Bits I)
    (i : I) (c u : Bool) : ℝ :=
  (if u = x i then (if c then T i x else 1) else 0) +
  (if c = true ∧ i ∈ S ∧ u = false then 1 - T i x else 0)

theorem adjusted_total (T : I → Bits I → ℝ) (x : Bits I) :
    UnitMass (adjusted T univ x) := by
  intro i c
  cases c <;> cases hx : x i <;> simp [adjusted,hx]

omit [Fintype I] in
theorem adjusted_else (T : I → Bits I → ℝ) (S : Finset I) (x : Bits I) (hj : j ≠ i)
    (c u : Bool) : adjusted T (insert i S) x j c u = adjusted T S x j c u := by
  simp [adjusted,hj]

theorem erase_adjustment (hr : Row m T) (hi : i ∉ S) (y : Bits I) (g : I → Bool) :
    (∑ x, m x * ∏ j, adjusted T (insert i S) x j (g j) (y j)) =
      ∑ x, m x * ∏ j, adjusted T S x j (g j) (y j) := by
  let f := fun x => ∏ j ∈ univ.erase i, adjusted T S x j (g j) (y j)
  have he (x) : (∏ j, adjusted T (insert i S) x j (g j) (y j)) =
      adjusted T (insert i S) x i (g i) (y i) * f x := by
    rw [← mul_prod_erase _ _ (mem_univ i)]
    exact congrArg (_ * ·) (prod_congr rfl fun j hj =>
      adjusted_else _ _ _ (mem_erase.mp hj).1 _ _)
  have he' (x) : (∏ j, adjusted T S x j (g j) (y j)) =
      adjusted T S x i (g i) (y i) * f x := (mul_prod_erase _ _ (mem_univ i)).symm
  simp_rw [he,he']
  by_cases hh : g i = true ∧ y i = false
  · rcases hr.neutral i with ht|⟨hg,ht⟩
    · simp [adjusted,ht]
    have hf : Ignores f i := by
      intro x z hx
      apply prod_congr rfl
      intro j hj
      have hn := (mem_erase.mp hj).1
      simp only [adjusted,hx j hn,hg j hn x z hx]
    have hu (x) : m x * (adjusted T (insert i S) x i (g i) (y i) * f x) =
        m x * (adjusted T S x i (g i) (y i) * f x) + (m x * f x - m x * (T i x * f x)) := by
      cases hx : x i <;> simp [adjusted,hi,hh.1,hh.2,hx]
      ring
    simp_rw [hu]
    rw [sum_add_distrib,sum_sub_distrib,ht f hf,sub_self,add_zero]
  · have heq (x) : adjusted T (insert i S) x i (g i) (y i) = adjusted T S x i (g i) (y i) := by
      simp [adjusted,hi,hh]
    simp_rw [heq]

end

end Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
