/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Directional Taylor remainders

Affine-line derivative identities keep the original normed-space direction.
A bound on the genuine third directional derivative controls the quadratic
Taylor remainder with the exact factor `1/6`, independently of dimension.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open Set
open scoped ContDiff
namespace Mettapedia.Analysis.DirectionalTaylor

/-- Exact derivatives along an affine line, with the original direction retained. -/
lemma iteratedDeriv_line_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E→ℝ) (hF : ContDiff ℝ ω F) (b A : E) (t : ℝ) (k : ℕ) :
    iteratedDeriv k (fun u : ℝ=>F (b+u • A)) t=
      iteratedFDeriv ℝ k F (b+t • A) (fun _ : Fin k=>A) :=by
  let L : ℝ→L[ℝ] E:=(ContinuousLinearMap.id ℝ ℝ).smulRight A
  have he : (fun u : ℝ=>F (b+u • A))=(fun x=>F (b+x)) ∘ L:=rfl
  have hg : ContDiff ℝ ω (fun x : E=>F (b+x)):=by
    simpa only [Function.comp_def,id_eq] using hF.comp (contDiff_const.add contDiff_id)
  rw [he,iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_right hg t (by simp),
    iteratedFDeriv_comp_add_left,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [L,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul]

/-- A local directional third derivative bounds the genuine quadratic Taylor remainder. -/
lemma cubic_taylor_remainder_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E→ℝ) (hF : ContDiff ℝ ω F) (b A : E) {K : ℝ} (_hK : 0≤K)
    (hthird : ∀t∈Set.Icc (0:ℝ) 1,
      |iteratedFDeriv ℝ 3 F (b+t • A) (fun _ : Fin 3=>A)|≤K) :
    |F (b+A)-F b-fderiv ℝ F b A-(1/2:ℝ)*fderiv ℝ (fderiv ℝ F) b A A|≤K/6 :=by
  let f : ℝ→ℝ:=fun t=>F (b+t • A)
  have hf : ContDiff ℝ ω f:=hF.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hw (k : ℕ) : iteratedDerivWithin k f (Set.Icc (0:ℝ) 1) 0=iteratedDeriv k f 0:=by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc (by norm_num))
        (hf.of_le (by simp)).contDiffAt (by norm_num : (0:ℝ)∈Set.Icc 0 1)]
  obtain ⟨t,ht,he⟩:=taylor_mean_remainder_lagrange_iteratedDeriv (f:=f) (n:=2)
    (x₀:=0) (x:=1) (by norm_num) ((hf.of_le (by simp)).contDiffOn)
  have ht0 : t∈Ioo (0:ℝ) 1:=by simpa only [Set.uIoo_of_lt zero_lt_one] using ht
  have ht' : t∈Set.Icc (0:ℝ) 1:=Ioo_subset_Icc_self ht0
  have hd:=iteratedDeriv_line_eq F hF b A t 3
  have hbound : |iteratedDeriv 3 f t|≤K:=by
    change |iteratedDeriv 3 (fun t : ℝ=>F (b+t • A)) t|≤K
    rw [hd];exact hthird t ht'
  have h1:=iteratedDeriv_line_eq F hF b A 0 1
  have h2:=iteratedDeriv_line_eq F hF b A 0 2
  simp only [zero_smul,add_zero,iteratedFDeriv_one_apply] at h1
  have hm : (fun _ : Fin 2=>A)=![A,A]:=by ext i;fin_cases i <;> rfl
  simp only [zero_smul,add_zero,hm,iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at h2
  have hpoly : taylorWithinEval f 2 (Set.uIcc (0:ℝ) 1) 0 1=
      F b+fderiv ℝ F b A+(1/2:ℝ)*fderiv ℝ (fderiv ℝ F) b A A:=by
    rw [Set.uIcc_of_le zero_le_one]
    norm_num only [taylorWithinEval_succ,taylor_within_zero_eval,Nat.factorial_succ,
      Nat.factorial_zero,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,zero_sub,sub_zero,
      one_pow,one_mul,mul_one,inv_one,one_smul,smul_eq_mul]
    rw [hw 1,hw 2,h1,h2]
    simp only [f,zero_smul,add_zero]
  rw [hpoly] at he
  norm_num at he
  have hh : |f 1-(F b+fderiv ℝ F b A+(1/2:ℝ)*fderiv ℝ (fderiv ℝ F) b A A)|≤K/6:=by
    rw [he,abs_div]
    norm_num only [abs_of_pos (by norm_num : (0:ℝ)<6)]
    exact div_le_div_of_nonneg_right hbound (by norm_num)
  have heq : F (b+A)-F b-fderiv ℝ F b A-(1/2:ℝ)*fderiv ℝ (fderiv ℝ F) b A A=
      f 1-(F b+fderiv ℝ F b A+(1/2:ℝ)*fderiv ℝ (fderiv ℝ F) b A A):=by
    dsimp [f]
    rw [one_smul]
    ring
  rw [heq]
  exact hh


end Mettapedia.Analysis.DirectionalTaylor
