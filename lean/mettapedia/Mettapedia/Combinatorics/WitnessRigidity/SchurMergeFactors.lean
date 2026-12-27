import Mettapedia.Combinatorics.WitnessRigidity.SchurMergeLift

/-!
# A rank-one pairing makes the merged code a product again
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

def Factors (w l r : I → ℚ) (s : Finset I) (A B : Code I) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, tally w s (x*y) = tally l s x * tally r s y

omit [Fintype I] in
theorem Factors.product (h : Factors w l r s A B) (hx : x ∈ A) (hy : y ∈ B) :
    collapse w s (x*y) = collapse l s x * collapse r s y := by
  funext i
  rw [Pi.mul_apply]
  by_cases m : i ∈ s
  · rw [collapse_in _ _ m,collapse_in _ _ m,collapse_in _ _ m,h x hx y hy]
  rw [collapse_out _ _ m,collapse_out _ _ m,collapse_out _ _ m,Pi.mul_apply]

omit [Fintype I] in
theorem Factors.shrink_mul (h : Factors w l r s A B) :
    shrink l s A * shrink r s B = shrink w s (A*B) := by
  apply le_antisymm
  · apply Submodule.mul_le.mpr
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨_,mul_mem_mul hx hy,h.product hx hy⟩
  rintro _ ⟨z,hz,rfl⟩
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro x hx y hy
    rw [h.product hx hy]
    exact mul_mem_mul ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  intro u v hu hv
  rw [map_add]
  exact add_mem hu hv

omit [Fintype I] in
theorem tally_scalar (c : ℚ) (w x : I → ℚ) (s : Finset I) :
    tally (c • w) s x = c * tally w s x := by
  simp only [tally_sum,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

omit [Fintype I] in
theorem factors_of_minor (ne : tally w s (x*y) ≠ 0)
    (h : ∀ f ∈ A, ∀ g ∈ B, tally w s (x*y) * tally w s (f*g) =
      tally w s (f*y) * tally w s (x*g)) :
    ∃ l r, Factors w l r s A B := by
  refine ⟨w*y,(tally w s (x*y))⁻¹ • (w*x),?_⟩
  intro f hf g hg
  rw [tally_scalar,← tally_mul w y,← tally_mul w x,mul_comm y f,mul_left_comm,
    ← h f hf g hg,inv_mul_cancel_left₀ ne]

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
