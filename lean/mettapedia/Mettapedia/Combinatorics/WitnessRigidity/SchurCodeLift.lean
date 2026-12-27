import Mettapedia.Combinatorics.WitnessRigidity.SchurCodeTransform

/-!
# Lifting all stable multipliers through the generic element
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g : I → ℚ}
variable [Fintype I]

def stabilizer (A : Code I) := sends A A

omit [Fintype I] in
theorem mem_stabilizer : x ∈ stabilizer A ↔ Stable A x := Iff.rfl

theorem stable_of_fibers (h : ∀ a, Stable A (mask (level x a))) : Stable A x := by
  have eq : ∑ a ∈ univ.image x, a • mask (level x a) = x := by
    funext i
    rw [Finset.sum_apply,sum_eq_single_of_mem (x i) (mem_image_of_mem _ (mem_univ i))]
    · rw [Pi.smul_apply,mask_on (mem_level.mpr rfl),smul_eq_mul,mul_one]
    intro b _ ne
    rw [Pi.smul_apply,mask_off (mt mem_level.mp ne.symm),smul_zero]
  apply mem_stabilizer.mp
  rw [← eq]
  exact sum_mem fun a _ => mem_stabilizer.mpr ((h a).smul a)

omit [Fintype I] in
theorem cancel (hx : ∀ i, x i ≠ 0) (z : I → ℚ) : (z/x)*x = z := by
  funext i
  exact div_mul_cancel₀ _ (hx i)

omit [Fintype I] in
theorem stable_ratio (hx : ∀ i, x i ≠ 0) (hz : z ∈ S)
    (step : ∀ y, y*x ∈ T → ∀ u ∈ S, y*u ∈ T) : Stable T (z/x) := by
  intro b hb
  rw [show (z/x)*b = (b/x)*z by rw [div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm z b]]
  exact step (b/x) (by rwa [cancel hx]) _ hz

theorem lift_stable (e : Extension A B S T x)
    (good : ∀ s : Finset I, (∀ b ∈ B, (mask s * x)*b ∈ A*B) → Stable (A*B) (mask s))
    (h : Stable T y) : Stable (A*B) y := by
  apply stable_of_fibers
  intro a
  apply good
  intro b hb
  rw [mul_comm _ x,mul_assoc]
  exact e.product (mul_mem_mul e.fixed (h.fiber a b (e.wider hb)))

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
