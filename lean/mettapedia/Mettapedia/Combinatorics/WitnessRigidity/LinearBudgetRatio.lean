import Mettapedia.Combinatorics.WitnessRigidity.JointTestEvent

/-!
# One price covering a finite collection of charges
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LinearBudget
open Finset JointTest
open scoped Classical

variable {I X : Type*} [Fintype X]

noncomputable section

/-- A nonnegative common multiplier exists exactly when every single
nonpositive row and every opposing pair pass the zero-budget test. -/
theorem one_price {a f : X → ℝ}
    (hn : ∀ x, a x ≤ 0 → f x ≤ 0)
    (hp : ∀ x y, 0 < a x → a y < 0 → (-a y) * f x + a x * f y ≤ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x, f x ≤ c * a x := by
  let S := insert 0 ((univ.filter fun x => 0 < a x).image fun x => f x / a x)
  have he : S.Nonempty := ⟨0,mem_insert_self ..⟩
  let c := S.max' he
  have hc : 0 ≤ c := le_max' _ _ (mem_insert_self ..)
  refine ⟨c,hc,?_⟩
  intro y
  rcases lt_trichotomy 0 (a y) with h|h|h
  · apply (div_le_iff₀ h).mp
    apply le_max'
    exact mem_insert_of_mem (mem_image_of_mem (fun x => f x / a x)
      (mem_filter.mpr ⟨mem_univ y,h⟩))
  · simpa only [← h,mul_zero] using hn y h.ge
  · have hh : c ≤ f y / a y := by
      apply max'_le
      intro b hb
      rcases mem_insert.mp hb with rfl|hb
      · exact div_nonneg_of_nonpos (hn y h.le) h.le
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
      have ht := (mem_filter.mp hx).2
      apply (le_div_iff_of_neg h).mpr
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ ht).mpr
      linarith [hp x y ht h]
    exact (le_div_iff_of_neg h).mp hh

end

end Mettapedia.Combinatorics.WitnessRigidity.LinearBudget
