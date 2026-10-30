/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.GaussianRealRows
import Mettapedia.ProbabilityTheory.ExponentialTiltEntropy
/-!
# Second moments of normalized Gaussian row laws

A scalar linear source with square bounded by R times the complete row
energy has second moment at most 2R/b under the actual density with
inverse coupling b>0. Exponential integrability and the normalized entropy
identity justify the bound. The positive coercivity constant used to
normalize the finite Gaussian does not enter its moment constant.

This is a quadratic probability law. No nonlinear measure comparison,
source normalizer estimate or Gibbs convexity hypothesis is inferred.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset MeasureTheory
open scoped Classical InnerProductSpace
namespace Mettapedia.ProbabilityTheory.GaussianRowMoments
open GaussianRealRows
variable {ι F : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A dual row estimate controls an actual normalized Gaussian second moment. -/
theorem linear_second_moment (L : (ι→ℝ)→ₗ[ℝ] F) (ell : (ι→ℝ)→ₗ[ℝ] ℝ)
    {γ b R : ℝ} (hγ : 0<γ) (hb : 0<b) (hR : 0<R)
    (hL : ∀x : ι→ℝ,γ*(∑i,(x i)^2)≤‖L x‖^2)
    (hell : ∀x : ι→ℝ,(ell x)^2≤R*‖L x‖^2) :
    Integrable (fun x=>(ell x)^2) (law L b) ∧
      b*(∫x,(ell x)^2 ∂law L b)≤2*R :=by
  let _ := law_probability L hγ hb hL
  let D : (ι→ℝ)→ₗ[ℝ] (Fin 1→ℝ):=
    {toFun:=fun x _=>ell x/Real.sqrt R
     map_add':=by intro x y;ext i;simp only [map_add,Pi.add_apply];ring
     map_smul':=by intro t x;ext i;simp only [map_smul,smul_eq_mul,Pi.smul_apply,RingHom.id_apply];ring}
  have hD (x : ι→ℝ) : (∑i,(D x i)^2)≤‖L x‖^2:=by
    change (∑_i : Fin 1,(ell x/Real.sqrt R)^2)≤_
    simp only [sum_const,Fintype.card_fin,card_univ,nsmul_eq_mul,Nat.cast_one,one_mul]
    rw [div_pow,Real.sq_sqrt hR.le]
    exact (div_le_iff₀ hR).mpr (by nlinarith only [hell x])
  let d : ℝ:=b/(4*R)
  have hd : 0<d:=by dsimp [d];positivity
  have heq : (fun x=>Real.exp (((1/2:ℝ)*b/2)*(∑i,(D x i)^2)))=
      (fun x=>Real.exp (d*(ell x)^2)) :=by
    funext x
    simp only [D,LinearMap.coe_mk,AddHom.coe_mk,sum_const,card_univ,Fintype.card_fin,
      Nat.cast_one,nsmul_eq_mul,one_mul,div_pow,Real.sq_sqrt hR.le]
    congr 1
    dsimp [d]
    ring
  have he:=source_integrable L D hγ hb (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1) hL hD
  have hlog:=(source_entropy L D hγ hb (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1) hL hD).2
  rw [heq] at he hlog
  have hi : Integrable (fun x=>(ell x)^2) (law L b):=by
    apply (he.const_mul d⁻¹).mono'
    · exact ((ell.continuous_of_finiteDimensional).pow 2).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun x=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        have hh : d*(ell x)^2≤Real.exp (d*(ell x)^2):=by linarith only [Real.add_one_le_exp (d*(ell x)^2)]
        apply (le_inv_mul_iff₀ hd).mpr
        nlinarith only [hh])
  have hj:=Mettapedia.ProbabilityTheory.ExponentialTiltEntropy.mean_le_log_integral_exp
    (law L b) (fun x=>d*(ell x)^2) (hi.const_mul d) he
  rw [integral_const_mul] at hj
  have hhalf : Real.log (1-(1/2:ℝ))= -Real.log 2:=by
    norm_num only [show (1:ℝ)-1/2=1/2 by norm_num]
    rw [Real.log_div (by norm_num : (1:ℝ)≠0) (by norm_num : (2:ℝ)≠0),Real.log_one,zero_sub]
  simp only [Fintype.card_fin,Nat.cast_one,hhalf] at hlog
  have hl : Real.log 2≤1:=by
    have hh:=Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at hh
    exact hh
  have hbound : d*(∫x,(ell x)^2 ∂law L b)≤(1/2:ℝ):=by linarith only [hj,hlog,hl]
  refine ⟨hi,?_⟩
  have hh:=mul_le_mul_of_nonneg_left hbound (by positivity : 0≤4*R)
  have hcancel : (4*R)*d=b:=by dsimp [d];field_simp
  rw [←mul_assoc,hcancel] at hh
  nlinarith only [hh]

end Mettapedia.ProbabilityTheory.GaussianRowMoments
