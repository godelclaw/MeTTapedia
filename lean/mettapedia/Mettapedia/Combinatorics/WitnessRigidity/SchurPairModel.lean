import Mettapedia.Combinatorics.WitnessRigidity.SchurMDSDistance

/-!
# The diagonal pairing with prescribed weights
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g w v : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

def tally (w : I → ℚ) (s : Finset I) : Dual ℚ (I → ℚ) where
  toFun x := ∑ i ∈ s, w i * x i
  map_add' x y := by simp [mul_add,sum_add_distrib]
  map_smul' c x := by simp [mul_left_comm _ c,mul_sum]

omit [Fintype I] in
theorem tally_sum (w x : I → ℚ) (s : Finset I) :
    tally w s x = ∑ i ∈ s, w i * x i := rfl

omit [Fintype I] in
theorem tally_mul (w x y : I → ℚ) (s : Finset I) :
    tally w s (x*y) = tally (w*x) s y := by
  simp only [tally_sum,Pi.mul_apply,mul_assoc]

omit [Fintype I] in
theorem tally_single (w : I → ℚ) (s : Finset I) (hi : i ∈ s) :
    tally w s (mask {i}) = w i := by
  simp [tally_sum,mask,mul_ite,hi]

omit [Fintype I] in
theorem tally_on (w : I → ℚ) (st : s ⊆ t) (hx : ∀ i ∈ t, i ∉ s → x i = 0) :
    tally w t x = tally w s x :=
  (sum_subset st (fun i m n => by rw [hx i m n,mul_zero])).symm

omit [Fintype I] in
theorem tally_mask (w x : I → ℚ) (st : s ⊆ t) :
    tally w t (mask s * x) = tally w s x := by
  rw [tally_on w st (by intro i _ n; rw [Pi.mul_apply,mask_off n,zero_mul])]
  exact sum_congr rfl fun i m => by rw [Pi.mul_apply,mask_on m,one_mul]

def dot (w : I → ℚ) : (I → ℚ) →ₗ[ℚ] Dual ℚ (I → ℚ) where
  toFun x := (tally w univ).comp (diag x)
  map_add' x y := by
    ext z
    simp [diag_apply,add_mul]
  map_smul' c x := by
    ext z
    simp [diag_apply]

theorem dot_apply (w x y : I → ℚ) : dot w x y = tally w univ (x*y) := rfl

theorem dot_bijective (ne : ∀ i, w i ≠ 0) : Function.Bijective (dot w) := by
  have inj : Function.Injective (dot w) := by
    intro x y eq
    funext i
    have e := LinearMap.congr_fun eq (mask {i})
    rw [dot_apply,dot_apply,tally_mul,tally_mul,tally_single _ _ (mem_univ i),
      tally_single _ _ (mem_univ i)] at e
    exact mul_left_cancel₀ (ne i) e
  exact (LinearEquiv.ofInjectiveOfFinrankEq (dot w) inj Subspace.dual_finrank_eq.symm).bijective

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
