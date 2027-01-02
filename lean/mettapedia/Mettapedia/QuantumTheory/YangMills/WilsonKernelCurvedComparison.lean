/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonWordTaylor
import Mettapedia.QuantumTheory.YangMills.WilsonKernelGlobalJets
import Mettapedia.QuantumTheory.YangMills.WilsonCumulantVariance
import Mettapedia.Analysis.HilbertNormJets
import Mettapedia.Analysis.DirectionalTaylor

/-!
# Global normalized Wilson kernel comparison at regular background paths

The actual log Haar normalizer has quaternion jets through order three
bounded by `2^60*(s+1)` on `1/2 <= norm q <= 1`. Existing thermal Haar
cumulants supply the radial derivatives; no Gaussian law replaces Haar.
Near zero means the finite comparison uses the global Lipschitz bound.

If every background path relative to its retained link has chord at most
theta <= 1/16, the full normalized kernel difference minus its genuine
fine-link first response and its relative-path reference cost is bounded
by `2^75*(s+1)*theta` times the sum of squared path budgets. The fluctuating
field ranges over the entire group, including vanishing path means. The
ordered-product normal contacts are included. Path overlap 2056 gives
lattice coefficient `2^87*(s+1)*theta` against squared fine-link chord mass.

For the unchanged calibration s=4*betaStart, beta>=1, betaStart<=2*beta,
p>=0 and beta>=256*p^2, theta=p/sqrt(beta) gives coefficient
`2^91*p/sqrt(beta)` against beta-normalized fine chord mass. Constants
precede volume, group fields and any use at a finite history level.

The first response is identified with differentiation along the same
relative imaginary fine-link directions as the curved action estimate.
It is not asserted affine in logarithmic coordinates. The background-path
alignment premise is explicit; regular retained plaquettes alone do not
supply it. All kernel normalizers and the relative reference cost remain.
Generated priors, Haar-chart contacts, local partition ratios, source
minimum shifts, actual bad-region activities and the signed reserve still
require separate estimates. No nonlinear integration theorem follows
from this pointwise kernel comparison alone.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Finset Set Filter
open MeasureTheory (volume Measure)
open scoped Classical Quaternion Topology InnerProductSpace ContDiff
namespace Mettapedia.QuantumTheory.YangMills.WilsonKernelCurvedComparison
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration SU2WilsonBlockIntegration.Thermal
open SU2WilsonAveragedKernel SU2WilsonAveragedClassical SU2WilsonAveragedHessian
open SU2WilsonAveragedNormalizer SU2WilsonAveragedNormalizerHessian SU2WilsonAveragedStein
open WilsonBlockElimination WilsonBoundaryResponse WilsonKernelGlobalJets WilsonCumulantVariance WilsonCumulantVariance.SU2Radial

private lemma logZ_lipschitz (s : ℝ) (q r : ℍ) :
    |Real.log (Z s q)-Real.log (Z s r)|≤|s| *‖q-r‖ := by
  have hd:=((contDiff_Z s).log (fun a=>(Z_pos s a).ne')).differentiable (by simp)
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x (_ : x∈(Set.univ : Set ℍ))=>hd x)
    (fun x _=>norm_logZ_fderiv s x) convex_univ (mem_univ r) (mem_univ q)

private lemma abs_logZ_le (s : ℝ) (q : ℍ) : |Real.log (Z s q)|≤|s| *‖q‖ := by
  have h0 : Z s 0=1:=by simp [Z,weight,pairing]
  simpa only [h0,Real.log_one,sub_zero] using logZ_lipschitz s q 0

private lemma contDiff_log_radialZ (s : ℝ) : ContDiff ℝ ω (fun r=>Real.log (radialZ s r)) := by
  exact (((contDiff_Z s).comp (contDiff_id.smul contDiff_const)).log
    (fun r=>(radialZ_pos s r).ne'))

private lemma radialLog_second (s : ℝ) :
    deriv (deriv (fun r=>Real.log (radialZ s r)))=fun r=>s^2*radialVariance (s*r) := by
  have he : deriv (fun r=>Real.log (radialZ s r))=fun r=>s*radialMean s r :=
    funext (fun r=>(hasDerivAt_log_radialZ s r).deriv)
  rw [he]
  funext r
  convert! ((hasDerivAt_radialMean_variance s r).const_mul s).deriv using 1
  ring

private lemma radialLog_third (s r : ℝ) :
    deriv (deriv (deriv (fun r=>Real.log (radialZ s r)))) r=
      deriv (deriv (deriv (radialRemainder s))) r := by
  rw [radialLog_second]
  have he : deriv (deriv (radialRemainder s))=fun t=>s^2*radialVariance (s*t) :=
    funext (fun t=>(hasDerivAt_deriv_radialRemainder s t).deriv)
  rw [he]

private lemma radialLog_jet_bound {s r : ℝ} (hs : 0≤s) (hr : (1/2:ℝ)≤r) (hr1 : r≤1)
    (k : ℕ) (hk : k≤3) :
    ‖iteratedFDeriv ℝ k (fun r=>Real.log (radialZ s r)) r‖≤1000*(s+1) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
  interval_cases k
  · simp only [iteratedDeriv_zero,radialZ]
    have h:=abs_logZ_le s (r • (1:ℍ))
    rw [abs_of_nonneg hs,norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0≤r by linarith),norm_one,mul_one] at h
    exact h.trans (by nlinarith only [hs,hr1])
  · rw [iteratedDeriv_one,(hasDerivAt_log_radialZ s r).deriv]
    have hmean : |radialMean s r|≤1 := by
      have h:=abs_expectation_le (volume : Measure SU2) (weight (s*r) 1) scalarMark
        (weight_pos _ _) (fun v=>show |scalarMark v|≤1 from abs_le.mpr (scalar_bounds v))
      rwa [expectation_scalar,←radialMean_scale] at h
    rw [abs_mul,abs_of_nonneg hs]
    exact (mul_le_mul_of_nonneg_left hmean hs).trans (by nlinarith only [hs])
  · simp only [iteratedDeriv_succ,iteratedDeriv_zero,radialLog_second]
    have h0 : 0≤s^2*radialVariance (s*r):=mul_nonneg (sq_nonneg _) (radialVariance_nonneg _)
    have hb : s^2*radialVariance (s*r)≤416 := by
      have h:=radialRemainder_second_le_fourSixteen hs hr
      rw [(hasDerivAt_deriv_radialRemainder s r).deriv] at h
      exact h.2
    rw [abs_of_nonneg h0]
    exact hb.trans (by nlinarith only [hs])
  · simp only [iteratedDeriv_succ,iteratedDeriv_zero]
    rw [radialLog_third]
    exact (abs_thirdDeriv_radialRemainder_le_half hs hr).trans (by nlinarith only [hs])

lemma logZ_jet_annulus {s : ℝ} (hs : 0≤s) (q : ℍ)
    (hhalf : (1/2:ℝ)≤‖q‖) (hone : ‖q‖≤1) (k : ℕ) (hk : k≤3) :
    ‖iteratedFDeriv ℝ k (fun q : ℍ=>Real.log (Z s q)) q‖≤(2:ℝ)^60*(s+1) := by
  let S : Set ℍ:={q | q≠0}
  have hS : IsOpen S:=isClosed_singleton.isOpen_compl
  have hq : q∈S:=by intro hz;rw [hz,norm_zero] at hhalf;linarith only [hhalf]
  have hn : ContDiffOn ℝ ω (fun q : ℍ=>‖q‖) S:=by
    intro x hx
    exact (contDiffAt_norm ℝ hx).contDiffWithinAt
  have hh:=norm_iteratedFDerivWithin_comp_le (contDiff_log_radialZ s).contDiffOn hn
    (by simp : (k:ℕ∞ω)≤ω) uniqueDiffOn_univ hS.uniqueDiffOn (mapsTo_univ _ _) hq
    (fun i hi=>by
      rw [iteratedFDerivWithin_univ]
      exact radialLog_jet_bound hs hhalf hone i (hi.trans hk))
    (fun i hi hik=>by
      rw [iteratedFDerivWithin_of_isOpen i hS hq]
      have h:=Mettapedia.Analysis.HilbertNormJets.norm_jet_annulus_bound q hhalf hone i (hik.trans hk)
      exact h.trans (le_self_pow₀ (by norm_num : (1:ℝ)≤3072) (by omega)))
  rw [iteratedFDerivWithin_of_isOpen k hS hq] at hh
  have he : (fun r=>Real.log (radialZ s r)) ∘ (fun q : ℍ=>‖q‖)=
      fun q : ℍ=>Real.log (Z s q) := by
    funext x
    dsimp only [Function.comp_apply,radialZ]
    rw [←Z_eq_radial]
  rw [he] at hh
  have hfac : (k.factorial : ℝ)≤6:=by exact_mod_cast (Nat.factorial_le hk : k.factorial≤(3:ℕ).factorial)
  have hpow : (3072:ℝ)^k≤3072^3:=pow_le_pow_right₀ (by norm_num) hk
  have hbudget : (k.factorial : ℝ)*(1000*(s+1))*3072^k≤(2:ℝ)^60*(s+1) := by
    calc
      _≤6*(1000*(s+1))*3072^3:=mul_le_mul
        (mul_le_mul_of_nonneg_right hfac (by positivity)) hpow (by positivity) (by positivity)
      _≤(2:ℝ)^60*(s+1):=by nlinarith only [hs]
  exact hh.trans hbudget

private lemma relativeKernelCost_smooth (s : ℝ) (v : SU2) :
    ContDiff ℝ ω (fun q : ℍ=>relativeKernelCost s q v) := by
  have he : (fun q : ℍ=>relativeKernelCost s q v)=
      fun q=>(-s)*pairing v q+Real.log (Z s q)+Real.log (rho s 1 1) :=
    funext (fun q=>relativeKernelCost_log s q v)
  rw [he]
  exact ((contDiff_const.mul ((innerSL ℝ (quaternion v)).contDiff)).add
    ((contDiff_Z s).log (fun q=>(Z_pos s q).ne'))).add contDiff_const

lemma relativeKernelCost_high_jet {s : ℝ} (hs : 0≤s) (q : ℍ)
    (hhalf : (1/2:ℝ)≤‖q‖) (hone : ‖q‖≤1) (v : SU2) (k : ℕ)
    (hk0 : 2≤k) (hk3 : k≤3) :
    ‖iteratedFDeriv ℝ k (fun q : ℍ=>relativeKernelCost s q v) q‖≤(2:ℝ)^60*(s+1) := by
  have he : fderiv ℝ (fderiv ℝ (fun q : ℍ=>relativeKernelCost s q v))=
      fderiv ℝ (fderiv ℝ (fun q : ℍ=>Real.log (Z s q))) :=
    funext (fun q=>relativeKernelCost_hessian s q v)
  have hn : ‖iteratedFDeriv ℝ k (fun q : ℍ=>relativeKernelCost s q v) q‖=
      ‖iteratedFDeriv ℝ k (fun q : ℍ=>Real.log (Z s q)) q‖ := by
    interval_cases k
    · rw [←norm_iteratedFDeriv_fderiv,←norm_iteratedFDeriv_fderiv,he]
      have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (x := q) (n := 0)
        (f := fderiv ℝ (fun a : ℍ => Real.log (Z s a)))
      exact h.trans (norm_iteratedFDeriv_fderiv (n := 1) (f := fun a : ℍ => Real.log (Z s a)))
    · rw [←norm_iteratedFDeriv_fderiv,←norm_iteratedFDeriv_fderiv,he]
      have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (x := q) (n := 1)
        (f := fderiv ℝ (fun a : ℍ => Real.log (Z s a)))
      exact h.trans (norm_iteratedFDeriv_fderiv (n := 2) (f := fun a : ℍ => Real.log (Z s a)))
  rw [hn]
  exact logZ_jet_annulus hs q hhalf hone k hk3

open Mettapedia.Analysis.DirectionalTaylor
section Mixed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hessian_value_bound (F : E→ℝ) (x a b : E) {K : ℝ}
    (hK : ‖iteratedFDeriv ℝ 2 F x‖≤K) :
    |fderiv ℝ (fderiv ℝ F) x a b|≤K*‖a‖*‖b‖ := by
  have h:=(iteratedFDeriv ℝ 2 F x).le_opNorm ![a,b]
  rw [iteratedFDeriv_two_apply] at h
  simp only [Real.norm_eq_abs,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at h
  exact h.trans ((mul_le_mul_of_nonneg_right hK (mul_nonneg (norm_nonneg a) (norm_nonneg b))).trans_eq (by ring))

private lemma hessian_variation (F : E→ℝ) (hF : ContDiff ℝ ω F) (x y d : E) {K : ℝ}
    (hK : ∀t∈Icc (0:ℝ) 1,‖iteratedFDeriv ℝ 3 F (x+t • y)‖≤K) :
    |fderiv ℝ (fderiv ℝ F) (x+y) d d-fderiv ℝ (fderiv ℝ F) x d d|≤K*‖y‖*‖d‖^2 := by
  let P:=hessianProbe F d d
  have hP:=hessianProbe_smooth F hF d d
  have hd (t : ℝ) : HasDerivAt (fun u=>P (x+u • y))
      (fderiv ℝ P (x+t • y) y) t :=
    ((hP.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t
      (by simpa using (((hasDerivAt_id t).smul_const y).const_add x))
  have hb (t : ℝ) (ht : t∈Ico (0:ℝ) 1) :
      ‖fderiv ℝ P (x+t • y) y‖≤K*‖y‖*‖d‖^2 := by
    have he:=hessianProbe_jet F hF d d (x+t • y) 1 (fun _=>y)
    rw [iteratedFDeriv_one_apply] at he
    rw [show fderiv ℝ P (x+t • y) y=_ from he]
    have hh:=(iteratedFDeriv ℝ 3 F (x+t • y)).le_opNorm (Fin.snoc (Fin.snoc (fun _ : Fin 1=>y) d) d)
    have hv : Fin.snoc (Fin.snoc (fun _ : Fin 1=>y) d) d=![y,d,d] :=by
      ext i
      fin_cases i <;> rfl
    rw [hv,Real.norm_eq_abs]
    rw [hv] at hh
    simp only [Real.norm_eq_abs,Fin.prod_univ_three,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] at hh
    apply hh.trans
    exact (mul_le_mul_of_nonneg_right (hK t (Ico_subset_Icc_self ht))
      (by positivity)).trans_eq (by ring)
  have hh:=norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _=>(hd t).hasDerivWithinAt) hb
  simpa only [one_smul,zero_smul,add_zero,Real.norm_eq_abs,P,hessianProbe] using hh

private lemma gradient_variation (F : E→ℝ) (hF : ContDiff ℝ ω F) (x y : E) {K : ℝ}
    (hK : ∀t∈Icc (0:ℝ) 1,‖iteratedFDeriv ℝ 2 F (x+t • y)‖≤K) :
    ‖fderiv ℝ F (x+y)-fderiv ℝ F x‖≤K*‖y‖ := by
  have hP:=hF.fderiv_right (m:=ω) (by simp)
  have hd (t : ℝ) : HasDerivAt (fun u=>fderiv ℝ F (x+u • y))
      (fderiv ℝ (fderiv ℝ F) (x+t • y) y) t :=
    ((hP.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t
      (by simpa using (((hasDerivAt_id t).smul_const y).const_add x))
  have hb (t : ℝ) (ht : t∈Ico (0:ℝ) 1) :
      ‖fderiv ℝ (fderiv ℝ F) (x+t • y) y‖≤K*‖y‖ := by
    apply (ContinuousLinearMap.le_opNorm _ y).trans
    have he : ‖fderiv ℝ (fderiv ℝ F) (x+t • y)‖=‖iteratedFDeriv ℝ 2 F (x+t • y)‖ := by
      rw [←norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    rw [he]
    exact mul_le_mul_of_nonneg_right (hK t (Ico_subset_Icc_self ht)) (norm_nonneg _)
  have hh:=norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _=>(hd t).hasDerivWithinAt) hb
  simpa only [one_smul,zero_smul,add_zero] using hh

private lemma hessian_direction_difference (F : E→ℝ) (x d e : E) {K : ℝ}
    (hK : ‖iteratedFDeriv ℝ 2 F x‖≤K) :
    |fderiv ℝ (fderiv ℝ F) x e e-fderiv ℝ (fderiv ℝ F) x d d|≤
      K*‖e-d‖*(‖e‖+‖d‖) := by
  have he : fderiv ℝ (fderiv ℝ F) x e e-fderiv ℝ (fderiv ℝ F) x d d=
      fderiv ℝ (fderiv ℝ F) x (e-d) e+fderiv ℝ (fderiv ℝ F) x d (e-d) := by
    simp only [map_sub,sub_apply]
    ring
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add (hessian_value_bound F x (e-d) e hK)
    (hessian_value_bound F x d (e-d) hK)).trans_eq (by ring))

private lemma affine_remainder_difference (F : E→ℝ) (hF : ContDiff ℝ ω F)
    (b c d e : E) {K : ℝ} (hK0 : 0≤K)
    (hsecond : ∀t∈Icc (0:ℝ) 1,‖iteratedFDeriv ℝ 2 F (c+t • e)‖≤K)
    (hthird : ∀t∈Icc (0:ℝ) 1,∀u∈Icc (0:ℝ) 1,
      ‖iteratedFDeriv ℝ 3 F ((b+t • d)+u • ((c-b)+t • (e-d)))‖≤K) :
    |F (c+e)-F c-fderiv ℝ F c e-(F (b+d)-F b-fderiv ℝ F b d)|≤
      (K*(‖c-b‖+‖e-d‖)*‖d‖^2+K*‖e-d‖*(‖e‖+‖d‖))/2 := by
  let H : ℝ→ℝ:=fun t=>F (c+t • e)-F (b+t • d)
  have hc : ContDiff ℝ ω (fun t : ℝ=>F (c+t • e)):=
    hF.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hb : ContDiff ℝ ω (fun t : ℝ=>F (b+t • d)):=
    hF.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hH : ContDiff ℝ ω H:=hc.sub hb
  have hjet (t : ℝ) : iteratedDeriv 2 H t=
      fderiv ℝ (fderiv ℝ F) (c+t • e) e e-fderiv ℝ (fderiv ℝ F) (b+t • d) d d := by
    rw [show H=(fun t : ℝ=>F (c+t • e))-(fun t : ℝ=>F (b+t • d)) from rfl,
      iteratedDeriv_sub ((hc.of_le (by simp)).contDiffAt) ((hb.of_le (by simp)).contDiffAt),
      iteratedDeriv_line_eq F hF c e,iteratedDeriv_line_eq F hF b d]
    simp only [iteratedFDeriv_two_apply]
  have hbound (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      |iteratedDeriv 2 H t|≤K*(‖c-b‖+‖e-d‖)*‖d‖^2+K*‖e-d‖*(‖e‖+‖d‖) := by
    have hv:=hessian_variation F hF (b+t • d) ((c-b)+t • (e-d)) d (hthird t ht)
    have he : b+t • d+((c-b)+t • (e-d))=c+t • e:=by rw [smul_sub];abel
    rw [he] at hv
    have hsmul : ‖t • (e-d)‖≤‖e-d‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hnorm : ‖(c-b)+t • (e-d)‖≤‖c-b‖+‖e-d‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl hsmul)
    have hv':=hv.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnorm hK0) (sq_nonneg _))
    have hd:=hessian_direction_difference F (c+t • e) d e (hsecond t ht)
    rw [hjet]
    have heq : fderiv ℝ (fderiv ℝ F) (c+t • e) e e-fderiv ℝ (fderiv ℝ F) (b+t • d) d d=
        (fderiv ℝ (fderiv ℝ F) (c+t • e) e e-fderiv ℝ (fderiv ℝ F) (c+t • e) d d)+
        (fderiv ℝ (fderiv ℝ F) (c+t • e) d d-fderiv ℝ (fderiv ℝ F) (b+t • d) d d):=by ring
    rw [heq]
    exact (abs_add_le _ _).trans ((add_le_add hd hv').trans_eq (by ring))
  have hh:=quadratic_taylor_remainder_le H hH (1:ℝ) (fun t ht=>by
    simpa only [smul_eq_mul,mul_one,iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
      Finset.prod_const_one,one_smul,one_mul] using hbound t ht)
  have hder : deriv H 0=fderiv ℝ F c e-fderiv ℝ F b d := by
    have he:=iteratedDeriv_sub (x:=0) ((hc.of_le (by simp : (1:ℕ∞ω)≤ω)).contDiffAt)
      ((hb.of_le (by simp : (1:ℕ∞ω)≤ω)).contDiffAt)
    have h1:=iteratedDeriv_line_eq F hF c e 0 1
    have h2:=iteratedDeriv_line_eq F hF b d 0 1
    change deriv ((fun t : ℝ=>F (c+t • e))-(fun t : ℝ=>F (b+t • d))) 0=_
    simpa only [iteratedDeriv_one,zero_smul,add_zero,iteratedFDeriv_one_apply,Pi.sub_apply] using
      he.trans (congrArg₂ (fun a b : ℝ=>a-b) h1 h2)
  rw [fderiv_apply_one_eq_deriv,hder] at hh
  convert! hh using 1
  congr 1
  simp only [H,one_smul,zero_smul,add_zero]
  ring
end Mixed

open SU2WilsonAveragedCurvature

private lemma logZ_fderiv_one (s : ℝ) (d : ℍ) :
    fderiv ℝ (fun q : ℍ=>Real.log (Z s q)) 1 d=s*radialMean s 1*d.re := by
  let q : ℝ→ℍ:=fun t=>1+t • d
  have hq : HasDerivAt q d 0 :=by
    simpa [q] using (((hasDerivAt_id (0:ℝ)).smul_const d).const_add (1:ℍ))
  have hn:=SU2WilsonAveragedHessian.hasDerivAt_norm hq (by simp [q])
  simp only [q,zero_smul,add_zero,norm_one,inner_one,div_one] at hn
  have hrad:=(hasDerivAt_log_radialZ s ‖q 0‖).comp (h := fun t => ‖q t‖) 0 hn
  have hd:=(((contDiff_Z s).log (fun a=>(Z_pos s a).ne')).differentiable
    (by simp) (q 0)).hasFDerivAt.comp_hasDerivAt (f := q) 0 hq
  have he : (fun t=>Real.log (Z s (q t)))=fun t=>Real.log (radialZ s ‖q t‖) := by
    funext t
    rw [Z_eq_radial]
    rfl
  change HasDerivAt (fun t=>Real.log (Z s (q t))) _ 0 at hd
  rw [he] at hd
  simpa only [q,zero_smul,add_zero,norm_one] using hd.unique hrad

private lemma relativeKernelCost_fderiv_one (s : ℝ) (d : ℍ) :
    fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) 1 d=s*(radialMean s 1-1)*d.re := by
  rw [relativeKernelCost_fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,
    quaternion_one,logZ_fderiv_one]
  change (-s)*⟪(1:ℍ),d⟫_ℝ+s*radialMean s 1*d.re=_
  rw [inner_one]
  ring

private lemma relativeKernelCost_lipschitz (s : ℝ) (q r : ℍ) :
    |relativeKernelCost s q 1-relativeKernelCost s r 1|≤2*|s| *‖q-r‖ := by
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x (_ : x∈(Set.univ : Set ℍ))=>(relativeKernelCost_smooth s 1).differentiable (by simp) x)
    (fun x _=>relativeKernelCost_first_bound s x 1) convex_univ (mem_univ r) (mem_univ q)

private def mix (t : ℝ) (q : ℍ) : ℍ:=1+t • (q-1)

private lemma mix_norm_le {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (q : ℍ) (hq : ‖q‖≤1) :
    ‖mix t q‖≤1 := by
  have he : mix t q=(1-t) • (1:ℍ)+t • q:=by dsimp [mix];module
  rw [he]
  have h:=norm_add_le ((1-t) • (1:ℍ)) (t • q)
  simp only [norm_smul,Real.norm_eq_abs,norm_one,mul_one,
    abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1] at h
  exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_left hq ht.1])

private lemma mix_chord_le {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (q : ℍ) :
    ‖mix t q-1‖≤‖q-1‖ := by
  simp only [mix,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

private lemma norm_product_chord_le (q r : ℍ) (hr : ‖r‖≤1) :
    ‖q*r-1‖≤‖q-1‖+‖r-1‖ := by
  have he : q*r-1=(q-1)*r+(r-1):=by noncomm_ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hr) le_rfl

private lemma average_smul (t : ℝ) (P : SU2WilsonAveragedCurvature.PathIndex→ℍ) :
    average (fun i=>t • P i)=t • average P:=by simp [average,Finset.smul_sum,smul_smul,mul_comm]

private lemma average_box_eq (a b : SU2WilsonAveragedCurvature.PathIndex→ℍ) (t u : ℝ) :
    average (fun i=>mix t (a i)*mix u (b i))=
      (1+t • average (fun i=>a i-1))+u •
        ((average b-1)+t • (average (fun i=>(a i-1)*b i)-average (fun i=>a i-1))) := by
  have he (i : SU2WilsonAveragedCurvature.PathIndex) : mix t (a i)*mix u (b i)=
      (1+t • (a i-1))+u • ((b i-1)+t • ((a i-1)*b i-(a i-1))) := by
    dsimp [mix]
    simp only [mul_add,add_mul,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,smul_add,smul_sub,one_mul,mul_one,smul_smul]
    module
  simp only [he,average_add,average_smul,average_sub,average_const]

private lemma average_box_bounds (a b : SU2WilsonAveragedCurvature.PathIndex→SU2) {θ : ℝ}
    (hb : ∀i,‖quaternion (b i)-1‖≤θ) (t u : ℝ)
    (ht : t∈Icc (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1) :
    ‖average (fun i=>mix t (quaternion (a i))*mix u (quaternion (b i)))‖≤1 ∧
    ‖average (fun i=>mix t (quaternion (a i))*mix u (quaternion (b i)))-1‖≤
      (∑i,‖quaternion (a i)-1‖)+θ := by
  have hθ : 0≤θ:=(norm_nonneg (quaternion (b (fun _=>0))-1)).trans (hb _)
  have hA : 0≤∑i,‖quaternion (a i)-1‖:=sum_nonneg (fun _ _=>norm_nonneg _)
  constructor
  · apply norm_average_le_one
    intro i
    rw [norm_mul]
    exact (mul_le_mul (mix_norm_le ht _ (norm_quaternion _).le)
      (mix_norm_le hu _ (norm_quaternion _).le) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [←average_const (1:ℍ),←average_sub]
    simp only [average_const]
    apply (average_norm_le _).trans
    have hp (i : SU2WilsonAveragedCurvature.PathIndex) :
        ‖mix t (quaternion (a i))*mix u (quaternion (b i))-1‖≤‖quaternion (a i)-1‖+θ := by
      exact (norm_product_chord_le _ _ (mix_norm_le hu _ (norm_quaternion _).le)).trans
        (add_le_add (mix_chord_le ht _) ((mix_chord_le hu _).trans (hb i)))
    calc
      _≤(1/16:ℝ)*∑i,(‖quaternion (a i)-1‖+θ):=mul_le_mul_of_nonneg_left
        (sum_le_sum (fun i _=>hp i)) (by norm_num)
      _=(1/16:ℝ)*(∑i,‖quaternion (a i)-1‖)+θ :=by
        simp only [sum_add_distrib,sum_const,card_univ]
        norm_num only [SU2WilsonAveragedCurvature.PathIndex,MaxwellAveragedBlock.Cell,Fintype.card_fun,Fintype.card_fin]
        ring
      _≤_:=by linarith only [hA]

private lemma relativeKernelCost_gradient_near {s θ : ℝ} (hs : 0≤s) (hθ : θ≤1/16)
    (q : ℍ) (hq : ‖q‖≤1) (hclose : ‖q-1‖≤θ) :
    ‖fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) q-
      fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) 1‖≤(2:ℝ)^60*(s+1)*θ := by
  have hb (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      ‖iteratedFDeriv ℝ 2 (fun q : ℍ=>relativeKernelCost s q 1) (1+t • (q-1))‖≤(2:ℝ)^60*(s+1) := by
    have hu:=mix_norm_le ht q hq
    have hc:=(mix_chord_le ht q).trans hclose
    have hl:=norm_sub_norm_le (1:ℍ) (mix t q)
    rw [norm_one,norm_sub_rev] at hl
    exact relativeKernelCost_high_jet hs _ (by linarith only [hc,hl,hθ]) hu 1 2 (by norm_num) (by norm_num)
  have hh:=gradient_variation _ (relativeKernelCost_smooth s 1) (1:ℍ) (q-1) hb
  rw [add_sub_cancel] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hclose (by positivity))


private lemma average_norm_le_const (P : SU2WilsonAveragedCurvature.PathIndex→ℍ) {B : ℝ}
    (hP : ∀i,‖P i‖≤B) : ‖average P‖≤B := by
  apply (average_norm_le P).trans
  have h:=mul_le_mul_of_nonneg_left (sum_le_sum (s:=Finset.univ) (fun i _=>hP i))
    (by norm_num : (0:ℝ)≤1/16)
  simpa [SU2WilsonAveragedCurvature.PathIndex,MaxwellAveragedBlock.Cell] using h

private lemma average_norm_le_sum (P : SU2WilsonAveragedCurvature.PathIndex→ℍ) :
    ‖average P‖≤∑i,‖P i‖ := by
  exact (average_norm_le P).trans (by linarith only [sum_nonneg (s:=univ) (f:=fun i=>‖P i‖) (fun _ _=>norm_nonneg _)])

private lemma path_chord_budgets (a b : SU2WilsonAveragedCurvature.PathIndex→SU2) {θ : ℝ}
    (hb : ∀i,‖quaternion (b i)-1‖≤θ) :
    ‖average (fun i=>quaternion (b i))-1‖≤θ ∧
    ‖average (fun i=>quaternion (a i)-1)‖≤∑i,‖quaternion (a i)-1‖ ∧
    ‖average (fun i=>(quaternion (a i)-1)*quaternion (b i))‖≤∑i,‖quaternion (a i)-1‖ ∧
    ‖average (fun i=>(quaternion (a i)-1)*quaternion (b i))-average (fun i=>quaternion (a i)-1)‖≤
      θ*(∑i,‖quaternion (a i)-1‖) := by
  refine ⟨?_,average_norm_le_sum _,?_,?_⟩
  · rw [←average_const (1:ℍ),←average_sub]
    exact average_norm_le_const _ hb
  · simpa only [norm_mul,norm_quaternion,mul_one] using
      average_norm_le_sum (fun i=>(quaternion (a i)-1)*quaternion (b i))
  · rw [←average_sub]
    have he (i : SU2WilsonAveragedCurvature.PathIndex) :
        (quaternion (a i)-1)*quaternion (b i)-(quaternion (a i)-1)=
          (quaternion (a i)-1)*(quaternion (b i)-1):=by noncomm_ring
    simp only [he]
    apply (average_norm_le_sum _).trans
    simp only [norm_mul,Finset.mul_sum]
    exact sum_le_sum (fun i _=>by nlinarith only [mul_le_mul_of_nonneg_left (hb i) (norm_nonneg (quaternion (a i)-1))])

private lemma path_mass_cauchy (a : SU2WilsonAveragedCurvature.PathIndex→SU2) :
    (∑i,‖quaternion (a i)-1‖)^2≤16*(∑i,‖quaternion (a i)-1‖^2) := by
  simpa [SU2WilsonAveragedCurvature.PathIndex,MaxwellAveragedBlock.Cell] using
    (sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun i=>‖quaternion (a i)-1‖))

private lemma small_path_affine_comparison {s θ : ℝ} (hs : 0≤s) (hθ : θ≤1/16)
    (a b : SU2WilsonAveragedCurvature.PathIndex→SU2)
    (hb : ∀i,‖quaternion (b i)-1‖≤θ)
    (hsmall : (∑i,‖quaternion (a i)-1‖)≤1/8) :
    |relativeKernelCost s (average (fun i=>quaternion (a i)*quaternion (b i))) 1-
      relativeKernelCost s (average (fun i=>quaternion (b i))) 1-
      fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) (average (fun i=>quaternion (b i)))
        (average (fun i=>(quaternion (a i)-1)*quaternion (b i)))-
      (relativeKernelCost s (average (fun i=>quaternion (a i))) 1-relativeKernelCost s 1 1-
        fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) 1 (average (fun i=>quaternion (a i)-1)))|≤
      32*((2:ℝ)^60*(s+1))*θ*(∑i,‖quaternion (a i)-1‖^2) := by
  let A:=∑i,‖quaternion (a i)-1‖
  let M:=∑i,‖quaternion (a i)-1‖^2
  let c:=average (fun i=>quaternion (b i))
  let d:=average (fun i=>quaternion (a i)-1)
  let e:=average (fun i=>(quaternion (a i)-1)*quaternion (b i))
  let K:=(2:ℝ)^60*(s+1)
  have hA : 0≤A:=sum_nonneg (fun _ _=>norm_nonneg _)
  have hM : 0≤M:=sum_nonneg (fun _ _=>sq_nonneg _)
  have hθ0 : 0≤θ:=(norm_nonneg (quaternion (b (fun _=>0))-1)).trans (hb _)
  have hK : 0≤K:=by dsimp [K];positivity
  have hc:=path_chord_budgets a b hb
  change ‖c-1‖≤θ ∧ ‖d‖≤A ∧ ‖e‖≤A ∧ ‖e-d‖≤θ*A at hc
  have hgeom (t u : ℝ) (ht : t∈Icc (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1) :
      (1/2:ℝ)≤‖(1+t • d)+u • ((c-1)+t • (e-d))‖ ∧
      ‖(1+t • d)+u • ((c-1)+t • (e-d))‖≤1 := by
    have hh:=average_box_bounds a b hb t u ht hu
    rw [average_box_eq] at hh
    change ‖1+t • d+u • (c-1+t • (e-d))‖≤1 ∧
      ‖(1+t • d+u • (c-1+t • (e-d)))-1‖≤A+θ at hh
    have hl:=norm_sub_norm_le (1:ℍ) ((1+t • d)+u • ((c-1)+t • (e-d)))
    rw [norm_one,norm_sub_rev] at hl
    exact ⟨by change A≤1/8 at hsmall;linarith only [hl,hh.2,hsmall,hθ],hh.1⟩
  have h2 (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      ‖iteratedFDeriv ℝ 2 (fun q : ℍ=>relativeKernelCost s q 1) (c+t • e)‖≤K := by
    have h:=hgeom t 1 ht ⟨by norm_num,le_rfl⟩
    have heq : 1+t • d+(1:ℝ) • (c-1+t • (e-d))=c+t • e:=by rw [one_smul,smul_sub];abel
    rw [heq] at h
    exact relativeKernelCost_high_jet hs _ h.1 h.2 1 2 (by norm_num) (by norm_num)
  have h3 (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
      ‖iteratedFDeriv ℝ 3 (fun q : ℍ=>relativeKernelCost s q 1)
        ((1+t • d)+u • ((c-1)+t • (e-d)))‖≤K :=
    relativeKernelCost_high_jet hs _ (hgeom t u ht hu).1 (hgeom t u ht hu).2 1 3 (by norm_num) (by norm_num)
  have hh:=affine_remainder_difference _ (relativeKernelCost_smooth s 1) 1 c d e hK h2 h3
  have he2 : (1:ℍ)+d=average (fun i=>quaternion (a i)) := by
    change (1:ℍ)+average (fun i=>quaternion (a i)-1)=_
    rw [average_sub,average_const]
    abel
  have he1' : c+e=average (fun i=>quaternion (a i)*quaternion (b i)) := by
    change average (fun i=>quaternion (b i))+average (fun i=>(quaternion (a i)-1)*quaternion (b i))=_
    rw [←average_add]
    congr 1
    funext i
    noncomm_ring
  rw [he1',he2] at hh
  apply hh.trans
  have hsum : ‖c-1‖+‖e-d‖≤θ*(1+A):=by linarith only [hc.1,hc.2.2.2]
  have hde : ‖e‖+‖d‖≤2*A:=by linarith only [hc.2.1,hc.2.2.1]
  have hd2 : ‖d‖^2≤A^2:=pow_le_pow_left₀ (norm_nonneg _) hc.2.1 2
  have hfirst:=mul_le_mul (mul_le_mul_of_nonneg_left hsum hK) hd2 (sq_nonneg _) (by positivity : 0≤K*(θ*(1+A)))
  have hsecond:=mul_le_mul (mul_le_mul_of_nonneg_left hc.2.2.2 hK) hde (by positivity : 0≤‖e‖+‖d‖) (by positivity : 0≤K*(θ*A))
  have hsum' : (K*(‖c-1‖+‖e-d‖)*‖d‖^2+K*‖e-d‖*(‖e‖+‖d‖))/2≤2*K*θ*A^2 := by
    have hA1 : A≤1:=by change A≤1/8 at hsmall;linarith only [hsmall]
    nlinarith only [hfirst,hsecond,mul_nonneg (mul_nonneg hK hθ0) (mul_nonneg (sq_nonneg A) (sub_nonneg.mpr hA1))]
  exact hsum'.trans ((mul_le_mul_of_nonneg_left (path_mass_cauchy a)
    (by positivity : 0≤2*K*θ)).trans_eq (by dsimp [A,M,K];ring))

private lemma kernel_frame_response_bound {s θ : ℝ} (hs : 0≤s) (hθ : θ≤1/16)
    (q : ℍ) (hq : ‖q‖≤1) (hclose : ‖q-1‖≤θ)
    (b : SU2) (hb : ‖quaternion b-1‖≤θ) (d : ℍ) :
    |fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) q (d*quaternion b)-
      fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) 1 d|≤
        2*((2:ℝ)^60*(s+1))*θ*‖d‖ := by
  let F:=fun q : ℍ=>relativeKernelCost s q 1
  let C:=fderiv ℝ F q
  let D:=fderiv ℝ F 1
  let K:=(2:ℝ)^60*(s+1)
  have hg : ‖C-D‖≤K*θ:=relativeKernelCost_gradient_near hs hθ q hq hclose
  have hθ0 : 0≤θ:=(norm_nonneg _).trans hb
  have h2s : 2*s≤K:=by dsimp [K];nlinarith only [hs]
  have he : C (d*quaternion b)-D d=(C-D) (d*quaternion b)+D (d*(quaternion b-1)) := by
    simp only [sub_apply,mul_sub,mul_one,map_sub]
    ring
  have hfirst : |(C-D) (d*quaternion b)|≤K*θ*‖d‖ := by
    have h:=ContinuousLinearMap.le_opNorm (C-D) (d*quaternion b)
    simp only [Real.norm_eq_abs,norm_mul,norm_quaternion,mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right hg (norm_nonneg d))
  have hsecond : |D (d*(quaternion b-1))|≤2*s*‖d‖*θ := by
    have h:=ContinuousLinearMap.le_opNorm D (d*(quaternion b-1))
    have hD : ‖D‖≤2*s:=by
      simpa only [abs_of_nonneg hs] using relativeKernelCost_first_bound s 1 1
    simp only [Real.norm_eq_abs,norm_mul] at h
    exact h.trans ((mul_le_mul hD (mul_le_mul_of_nonneg_left hb (norm_nonneg d))
      (by positivity) (by positivity)).trans_eq (by ring))
  change |C (d*quaternion b)-D d|≤2*K*θ*‖d‖
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add hfirst hsecond).trans (by
    nlinarith only [mul_le_mul_of_nonneg_right h2s (mul_nonneg hθ0 (norm_nonneg d))]))

/-- Near an aligned unit background, imaginary word-response errors have
an extra background chord factor. The normalizer is differentiated exactly. -/
lemma kernel_imaginary_response_bound {s θ : ℝ} (hs : 0≤s) (hθ : θ≤1/16)
    (q : ℍ) (hq : ‖q‖≤1) (hclose : ‖q-1‖≤θ)
    (b : SU2) (hb : ‖quaternion b-1‖≤θ) (d : ℍ) (hd : d.re=0) :
    |fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) q (d*quaternion b)|≤
      2*((2:ℝ)^60*(s+1))*θ*‖d‖ := by
  have h:=kernel_frame_response_bound hs hθ q hq hclose b hb d
  rwa [relativeKernelCost_fderiv_one,hd,mul_zero,sub_zero] at h

private lemma kernel_normal_contact_bound {s θ : ℝ} (hs : 0≤s) (hθ : θ≤1/16)
    (q : ℍ) (hq : ‖q‖≤1) (hclose : ‖q-1‖≤θ)
    (a b : SU2) (hb : ‖quaternion b-1‖≤θ) :
    |fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) q ((quaternion a-1)*quaternion b)-
      fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) q ((quaternion a).im*quaternion b)-
      fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) 1 (quaternion a-1)|≤
      ((2:ℝ)^60*(s+1))*θ*‖quaternion a-1‖^2 := by
  have hh:=kernel_frame_response_bound hs hθ q hq hclose b hb (quaternion a-1-(quaternion a).im)
  rw [WilsonActionTaylor.norm_unit_normal_error] at hh
  have hz : fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) 1 (quaternion a).im=0 := by
    rw [relativeKernelCost_fderiv_one,Quaternion.re_im,mul_zero]
  have he : fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) q
      ((quaternion a-1-(quaternion a).im)*quaternion b)-
      fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) 1 (quaternion a-1-(quaternion a).im)=
      fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) q ((quaternion a-1)*quaternion b)-
      fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) q ((quaternion a).im*quaternion b)-
      fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) 1 (quaternion a-1) := by
    rw [sub_mul,map_sub,map_sub,hz,sub_zero]
  rw [he] at hh
  exact hh.trans_eq (by ring)

private lemma clm_average (C : ℍ→L[ℝ] ℝ) (P : SU2WilsonAveragedCurvature.PathIndex→ℍ) :
    C (average P)=(1/16:ℝ)*∑i,C (P i) := by
  simp only [average,map_smul,map_sum,smul_eq_mul]

private lemma path_normal_contact_bound {s θ : ℝ} (hs : 0≤s) (hθ : θ≤1/16)
    (a b : SU2WilsonAveragedCurvature.PathIndex→SU2)
    (hb : ∀i,‖quaternion (b i)-1‖≤θ) :
    |fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) (average (fun i=>quaternion (b i)))
        (average (fun i=>(quaternion (a i)-1)*quaternion (b i)))-
      fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) (average (fun i=>quaternion (b i)))
        (average (fun i=>(quaternion (a i)).im*quaternion (b i)))-
      fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) 1 (average (fun i=>quaternion (a i)-1))|≤
      ((2:ℝ)^60*(s+1))*θ*(∑i,‖quaternion (a i)-1‖^2) := by
  let q:=average (fun i=>quaternion (b i))
  let C:=fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) q
  let D:=fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) 1
  let K:=(2:ℝ)^60*(s+1)
  have hq : ‖q‖≤1:=norm_average_le_one _ (fun i=>(norm_quaternion _).le)
  have hclose : ‖q-1‖≤θ:=(path_chord_budgets a b hb).1
  have hθ0 : 0≤θ:=(norm_nonneg _).trans (hb (fun _=>0))
  have hp (i : SU2WilsonAveragedCurvature.PathIndex):=kernel_normal_contact_bound hs hθ q hq hclose (a i) (b i) (hb i)
  have he : C (average (fun i=>(quaternion (a i)-1)*quaternion (b i)))-
      C (average (fun i=>(quaternion (a i)).im*quaternion (b i)))-
      D (average (fun i=>quaternion (a i)-1))=
      (1/16:ℝ)*∑i,(C ((quaternion (a i)-1)*quaternion (b i))-
        C ((quaternion (a i)).im*quaternion (b i))-D (quaternion (a i)-1)) := by
    simp only [clm_average,sum_sub_distrib,mul_sub]
  change |C _-C _-D _|≤K*θ*(∑i,‖quaternion (a i)-1‖^2)
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/16)]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)).trans
  have hh:=sum_le_sum (s:=univ) (fun i _=>hp i)
  rw [←mul_sum] at hh
  exact (mul_le_mul_of_nonneg_left hh (by norm_num)).trans (by
    change (1/16:ℝ)*(K*θ*(∑i,‖quaternion (a i)-1‖^2))≤_
    have h0 : 0≤K*θ*(∑i,‖quaternion (a i)-1‖^2):=by dsimp [K];positivity
    linarith only [h0])

private lemma path_score_bound {s θ : ℝ} (hs : 0≤s) (hθ : θ≤1/16)
    (a b : SU2WilsonAveragedCurvature.PathIndex→SU2)
    (hb : ∀i,‖quaternion (b i)-1‖≤θ) :
    |fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) (average (fun i=>quaternion (b i)))
      (average (fun i=>(quaternion (a i)).im*quaternion (b i)))|≤
      2*((2:ℝ)^60*(s+1))*θ := by
  let q:=average (fun i=>quaternion (b i))
  let C:=fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) q
  let K:=(2:ℝ)^60*(s+1)
  have hq : ‖q‖≤1:=norm_average_le_one _ (fun i=>(norm_quaternion _).le)
  have hclose : ‖q-1‖≤θ:=(path_chord_budgets a b hb).1
  have hθ0 : 0≤θ:=(norm_nonneg _).trans (hb (fun _=>0))
  have hp (i : SU2WilsonAveragedCurvature.PathIndex) :
      |C ((quaternion (a i)).im*quaternion (b i))|≤2*K*θ := by
    have h:=kernel_frame_response_bound hs hθ q hq hclose (b i) (hb i) (quaternion (a i)).im
    rw [relativeKernelCost_fderiv_one,Quaternion.re_im,mul_zero,sub_zero] at h
    have hi : ‖(quaternion (a i)).im‖≤1:=
      (WilsonActionTaylor.norm_quaternion_im_le _).trans_eq (norm_quaternion _)
    exact h.trans (mul_le_of_le_one_right (by positivity) hi)
  change |C _|≤2*K*θ
  rw [clm_average,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/16)]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)).trans
  have hh:=mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) (fun i _=>hp i))
    (by norm_num : (0:ℝ)≤1/16)
  simpa [SU2WilsonAveragedCurvature.PathIndex,MaxwellAveragedBlock.Cell] using hh

private lemma path_value_difference_bound {s θ : ℝ} (hs : 0≤s)
    (a b : SU2WilsonAveragedCurvature.PathIndex→SU2)
    (hb : ∀i,‖quaternion (b i)-1‖≤θ) :
    |relativeKernelCost s (average (fun i=>quaternion (a i)*quaternion (b i))) 1-
      relativeKernelCost s (average (fun i=>quaternion (b i))) 1-
      relativeKernelCost s (average (fun i=>quaternion (a i))) 1+relativeKernelCost s 1 1|≤4*s*θ := by
  have hθ0 : 0≤θ:=(norm_nonneg _).trans (hb (fun _=>0))
  have hleft : ‖average (fun i=>quaternion (a i)*quaternion (b i))-average (fun i=>quaternion (a i))‖≤θ := by
    rw [←average_sub]
    have he (i : SU2WilsonAveragedCurvature.PathIndex) :
        quaternion (a i)*quaternion (b i)-quaternion (a i)=quaternion (a i)*(quaternion (b i)-1):=by noncomm_ring
    simp only [he]
    exact average_norm_le_const _ (fun i=>by simpa only [norm_mul,norm_quaternion,one_mul] using hb i)
  have hright : ‖average (fun i=>quaternion (b i))-1‖≤θ:=(path_chord_budgets a b hb).1
  have h1:=relativeKernelCost_lipschitz s (average (fun i=>quaternion (a i)*quaternion (b i)))
    (average (fun i=>quaternion (a i)))
  have h2:=relativeKernelCost_lipschitz s (average (fun i=>quaternion (b i))) 1
  rw [abs_of_nonneg hs] at h1 h2
  have he : relativeKernelCost s (average (fun i=>quaternion (a i)*quaternion (b i))) 1-
      relativeKernelCost s (average (fun i=>quaternion (b i))) 1-
      relativeKernelCost s (average (fun i=>quaternion (a i))) 1+relativeKernelCost s 1 1=
      (relativeKernelCost s (average (fun i=>quaternion (a i)*quaternion (b i))) 1-
        relativeKernelCost s (average (fun i=>quaternion (a i))) 1)-
      (relativeKernelCost s (average (fun i=>quaternion (b i))) 1-relativeKernelCost s 1 1):=by ring
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans (by
    nlinarith only [mul_le_mul_of_nonneg_left hleft (by positivity : 0≤2*s),
      mul_le_mul_of_nonneg_left hright (by positivity : 0≤2*s)]))

/-- The normalized kernel comparison is global in the sixteen fluctuating
paths, including zero path means. The background paths stay near the
retained link. The imaginary path score is explicit. -/
theorem path_curved_comparison {s θ : ℝ} (hs : 0≤s) (hθ : θ≤1/16)
    (a b : SU2WilsonAveragedCurvature.PathIndex→SU2)
    (hb : ∀i,‖quaternion (b i)-1‖≤θ) :
    |relativeKernelCost s (average (fun i=>quaternion (a i)*quaternion (b i))) 1-
      relativeKernelCost s (average (fun i=>quaternion (b i))) 1-
      relativeKernelCost s (average (fun i=>quaternion (a i))) 1+relativeKernelCost s 1 1-
      fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) (average (fun i=>quaternion (b i)))
        (average (fun i=>(quaternion (a i)).im*quaternion (b i)))|≤
      (2:ℝ)^74*(s+1)*θ*(∑i,‖quaternion (a i)-1‖^2) := by
  let A:=∑i,‖quaternion (a i)-1‖
  let M:=∑i,‖quaternion (a i)-1‖^2
  let K:=(2:ℝ)^60*(s+1)
  have hA : 0≤A:=sum_nonneg (fun _ _=>norm_nonneg _)
  have hM : 0≤M:=sum_nonneg (fun _ _=>sq_nonneg _)
  have hθ0 : 0≤θ:=(norm_nonneg _).trans (hb (fun _=>0))
  have hK : 0≤K:=by dsimp [K];positivity
  by_cases hsmall : A≤1/8
  · have h1:=small_path_affine_comparison hs hθ a b hb hsmall
    have h2:=path_normal_contact_bound hs hθ a b hb
    have he : relativeKernelCost s (average (fun i=>quaternion (a i)*quaternion (b i))) 1-
        relativeKernelCost s (average (fun i=>quaternion (b i))) 1-
        relativeKernelCost s (average (fun i=>quaternion (a i))) 1+relativeKernelCost s 1 1-
        fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) (average (fun i=>quaternion (b i)))
          (average (fun i=>(quaternion (a i)).im*quaternion (b i)))=
        (relativeKernelCost s (average (fun i=>quaternion (a i)*quaternion (b i))) 1-
        relativeKernelCost s (average (fun i=>quaternion (b i))) 1-
        fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) (average (fun i=>quaternion (b i)))
          (average (fun i=>(quaternion (a i)-1)*quaternion (b i)))-
        (relativeKernelCost s (average (fun i=>quaternion (a i))) 1-relativeKernelCost s 1 1-
          fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) 1 (average (fun i=>quaternion (a i)-1))))+
        (fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) (average (fun i=>quaternion (b i)))
          (average (fun i=>(quaternion (a i)-1)*quaternion (b i)))-
        fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) (average (fun i=>quaternion (b i)))
          (average (fun i=>(quaternion (a i)).im*quaternion (b i)))-
        fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) 1 (average (fun i=>quaternion (a i)-1))) := by ring
    rw [he]
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans (by
      change 32*K*θ*M+K*θ*M≤(2:ℝ)^74*(s+1)*θ*M
      dsimp [K]
      nlinarith only [mul_nonneg hθ0 hM,mul_nonneg hs (mul_nonneg hθ0 hM)]))
  · have h1:=path_value_difference_bound hs a b hb
    have h2:=path_score_bound hs hθ a b hb
    apply (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
    have hcs:=path_mass_cauchy a
    change A^2≤16*M at hcs
    have hMmin : (1/1024:ℝ)≤M := by
      have hAmin : 1/8<A:=lt_of_not_ge hsmall
      nlinarith only [hcs,mul_self_le_mul_self (by norm_num : (0:ℝ)≤1/8) hAmin.le]
    have h2s : s≤K:=by dsimp [K];nlinarith only [hs]
    have hbig : 6≤(16384:ℝ)*M:=by linarith only [hMmin]
    have hp:=mul_le_mul_of_nonneg_left hbig (mul_nonneg hK hθ0)
    change 4*s*θ+2*K*θ≤(2:ℝ)^74*(s+1)*θ*M
    dsimp [K] at hp h2s ⊢
    nlinarith only [hp,mul_le_mul_of_nonneg_right h2s hθ0]

open WilsonActionTaylor

/-- The true word response replaces the imaginary relative-product response,
with a quadratic chord error and no restriction on the fluctuating words. -/
theorem word_family_curved_comparison {s θ : ℝ} (hs : 0≤s) (hθ : θ≤1/16)
    (xs : SU2WilsonAveragedCurvature.PathIndex→List (SU2×SU2))
    (hb : ∀i,‖quaternion (((xs i).map Prod.snd).prod)-1‖≤θ) :
    |relativeKernelCost s (average (fun i=>quaternion (((xs i).map Prod.fst).prod))) 1-
      relativeKernelCost s (average (fun i=>quaternion (((xs i).map Prod.snd).prod))) 1-
      fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1)
        (average (fun i=>quaternion (((xs i).map Prod.snd).prod)))
        (average (fun i=>wordRelativeScore (xs i)*quaternion (((xs i).map Prod.snd).prod)))-
      relativeKernelCost s (average (fun i=>quaternion
        ((((xs i).map Prod.fst).prod)*(((xs i).map Prod.snd).prod)⁻¹))) 1+
      relativeKernelCost s 1 1|≤
      (2:ℝ)^75*(s+1)*θ*∑i,(((xs i).map (fun p=>‖quaternion p.1-quaternion p.2‖)).sum)^2 := by
  let a:=fun i=>(((xs i).map Prod.fst).prod)*(((xs i).map Prod.snd).prod)⁻¹
  let b:=fun i=>((xs i).map Prod.snd).prod
  let D:=fun i=>((xs i).map (fun p=>‖quaternion p.1-quaternion p.2‖)).sum
  let q:=average (fun i=>quaternion (b i))
  let C:=fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) q
  let K:=(2:ℝ)^60*(s+1)
  have hθ0 : 0≤θ:=(norm_nonneg _).trans (hb (fun _=>0))
  have hq : ‖q‖≤1:=norm_average_le_one _ (fun i=>(norm_quaternion _).le)
  have hclose : ‖q-1‖≤θ:=(path_chord_budgets (fun _=>1) b hb).1
  have hbase:=path_curved_comparison hs hθ a b hb
  have he (i : SU2WilsonAveragedCurvature.PathIndex) : quaternion (a i)*quaternion (b i)=
      quaternion (((xs i).map Prod.fst).prod) := by
    rw [←quaternion_mul]
    simp only [a,b,inv_mul_cancel_right]
  simp_rw [he] at hbase
  have hm : (∑i,‖quaternion (a i)-1‖^2)≤∑i,(D i)^2 := by
    apply sum_le_sum
    intro i _
    apply pow_le_pow_left₀ (norm_nonneg _)
    dsimp only [a,D]
    rw [norm_relative_chord]
    exact norm_word_difference (xs i)
  have hc (i : SU2WilsonAveragedCurvature.PathIndex) :
      |C ((quaternion (a i)).im*quaternion (b i))-
        C (wordRelativeScore (xs i)*quaternion (b i))|≤K*θ*(D i)^2 := by
    let d:=(quaternion (a i)).im-wordRelativeScore (xs i)
    have hd : d.re=0:=by simp only [d,Quaternion.re_sub,Quaternion.re_im,wordRelativeScore_re,sub_zero]
    have hh:=kernel_imaginary_response_bound hs hθ q hq hclose (b i) (hb i) d hd
    have heq : C (d*quaternion (b i))=C ((quaternion (a i)).im*quaternion (b i))-
        C (wordRelativeScore (xs i)*quaternion (b i)):=by simp only [d,sub_mul,map_sub]
    change |C (d*quaternion (b i))|≤_ at hh
    rw [heq] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left (norm_word_score_error (xs i))
      (by positivity)).trans_eq (by dsimp [K,D];ring))
  have hcontact : |C (average (fun i=>(quaternion (a i)).im*quaternion (b i)))-
      C (average (fun i=>wordRelativeScore (xs i)*quaternion (b i)))|≤K*θ*∑i,(D i)^2 := by
    rw [clm_average,clm_average,←mul_sub,←sum_sub_distrib,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<1/16)]
    apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)).trans
    have hh:=sum_le_sum (s:=univ) (fun i _=>hc i)
    rw [←mul_sum] at hh
    exact (mul_le_mul_of_nonneg_left hh (by norm_num)).trans (by
      have h0 : 0≤K*θ*∑i,(D i)^2:=by dsimp [K];positivity
      linarith only [h0])
  let A:=relativeKernelCost s (average (fun i=>quaternion (((xs i).map Prod.fst).prod))) 1-
    relativeKernelCost s q 1-relativeKernelCost s (average (fun i=>quaternion (a i))) 1+
    relativeKernelCost s 1 1
  suffices |A-C (average (fun i=>wordRelativeScore (xs i)*quaternion (b i)))|≤
      (2:ℝ)^75*(s+1)*θ*∑i,(D i)^2 by
    convert this using 1
    congr 1
    dsimp [A,C,q,a,b]
    ring
  have heq : A-C (average (fun i=>wordRelativeScore (xs i)*quaternion (b i)))=
      (A-C (average (fun i=>(quaternion (a i)).im*quaternion (b i))))+
      (C (average (fun i=>(quaternion (a i)).im*quaternion (b i)))-
        C (average (fun i=>wordRelativeScore (xs i)*quaternion (b i)))):=by ring
  rw [heq]
  apply (abs_add_le _ _).trans ((add_le_add hbase hcontact).trans ?_)
  have hh:=mul_le_mul_of_nonneg_left hm (by positivity : 0≤(2:ℝ)^74*(s+1)*θ)
  change (2:ℝ)^74*(s+1)*θ*(∑i,‖quaternion (a i)-1‖^2)+K*θ*(∑i,(D i)^2)≤_
  dsimp [K]
  have h0 : 0≤θ*∑i,(D i)^2:=by positivity
  nlinarith only [hh,h0,mul_nonneg hs h0]

open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration SU2WilsonAveragedKernel
open SU2WilsonAveragedClassical SU2WilsonAveragedPaths SU2WilsonAveragedCurvature
open SU2WilsonAveragedNormalizerHessian WilsonActionTaylor StrongCouplingCrossing WilsonDyadicGeometry
open WilsonFlatKineticComparison

lemma relativeKernelCost_retained_frame (s : ℝ) (q : ℍ) (V : SU2) :
    relativeKernelCost s q V=relativeKernelCost s (q*quaternion V⁻¹) 1 := by
  have h:=rho_frame s 1 V V q
  simp only [frame_apply,quaternion_one,one_mul,mul_inv_cancel] at h
  unfold relativeKernelCost
  rw [h]

/-- Exact response in the original fine-link imaginary relative scores. -/
def cellFirstResponse {n : ℕ} (s : ℝ) (U W : Link 4 (doubleIndex n)→SU2)
    (V : SU2) (l : Link 4 n) : ℝ :=
  fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) (mean W l*quaternion V⁻¹)
    (average (fun i=>averagedPathFineScore U W l i*quaternion (path W l i*V⁻¹)))

lemma hasDerivAt_cellFirstResponse {n : ℕ} (s : ℝ) (U W : Link 4 (doubleIndex n)→SU2)
    (V : SU2) (l : Link 4 n) :
    HasDerivAt (fun t=>relativeKernelCost s
      (mean (leftVariation W (fun e=>relativeScore (U e) (W e)) t) l) V)
      (cellFirstResponse s U W V l) 0 := by
  let f:=leftVariation W (fun e=>relativeScore (U e) (W e))
  have hf : f 0=W:=leftVariation_zero _ _
  have hm:= (HasDerivAt.sum (u:=Finset.univ) (fun i _=>
    (hasDerivAt_averagedPathFineScore U W l i).mul_const (quaternion V⁻¹))).const_smul (1/16:ℝ)
  have he : (fun t=>(1/16:ℝ) • ∑i,quaternion (path (f t) l i)*quaternion V⁻¹)=
      fun t=>mean (f t) l*quaternion V⁻¹ := by
    funext t
    simp only [mean,←Finset.sum_mul,smul_mul_assoc]
  change HasDerivAt (fun t=>(1/16:ℝ) • ∑i,quaternion (path (f t) l i)*quaternion V⁻¹) _ 0 at hm
  rw [he] at hm
  have hg:=((relativeKernelCost_smooth s 1).differentiable (by simp)
    (mean (f 0) l*quaternion V⁻¹)).hasFDerivAt.comp_hasDerivAt (f := fun t => mean (f t) l * quaternion V⁻¹) 0 hm
  simp only [hf] at hg
  have heq : (fun t=>relativeKernelCost s (mean (f t) l) V)=
      fun t=>relativeKernelCost s (mean (f t) l*quaternion V⁻¹) 1 :=
    funext (fun t=>relativeKernelCost_retained_frame s _ V)
  rw [heq]
  simpa only [Function.comp_def,cellFirstResponse,average,quaternion_mul,mul_assoc] using hg

private lemma cell_score_contact {n : ℕ} {s θ : ℝ} (hs : 0≤s) (hθ : θ≤1/16)
    (U W : Link 4 (doubleIndex n)→SU2) (V : SU2) (l : Link 4 n)
    (hW : ∀i,‖quaternion (path W l i*V⁻¹)-1‖≤θ) :
    |fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) (mean W l*quaternion V⁻¹)
        (average (fun i=>(quaternion (path U l i*(path W l i)⁻¹)).im*quaternion (path W l i*V⁻¹)))-
      cellFirstResponse s U W V l|≤
      ((2:ℝ)^60*(s+1))*θ*(∑i,(pathBudget (fun e=>‖quaternion (U e)-quaternion (W e)‖) l i)^2) := by
  let b:=fun i=>path W l i*V⁻¹
  let q:=average (fun i=>quaternion (b i))
  let C:=fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) q
  let K:=(2:ℝ)^60*(s+1)
  have hqeq : q=mean W l*quaternion V⁻¹:=by
    simp only [q,b,quaternion_mul]
    rw [average_mul_const]
    rfl
  have hq : ‖q‖≤1:=norm_average_le_one _ (fun i=>(norm_quaternion _).le)
  have hclose : ‖q-1‖≤θ:=(path_chord_budgets (fun _=>1) b hW).1
  have hθ0 : 0≤θ:=(norm_nonneg _).trans (hW (fun _=>0))
  have hp (i : SU2WilsonAveragedCurvature.PathIndex) :
      |C ((quaternion (path U l i*(path W l i)⁻¹)).im*quaternion (b i))-
        C (averagedPathFineScore U W l i*quaternion (b i))|≤
      K*θ*(pathBudget (fun e=>‖quaternion (U e)-quaternion (W e)‖) l i)^2 := by
    let d:=(quaternion (path U l i*(path W l i)⁻¹)).im-averagedPathFineScore U W l i
    have hd0 : d.re=0:=by simp only [d,Quaternion.re_sub,Quaternion.re_im,averagedPathFineScore_re,sub_zero]
    have hh:=kernel_imaginary_response_bound hs hθ q hq hclose (b i) (hW i) d hd0
    have he : C (d*quaternion (b i))=C ((quaternion (path U l i*(path W l i)⁻¹)).im*quaternion (b i))-
        C (averagedPathFineScore U W l i*quaternion (b i)) := by
      dsimp only [d]
      rw [sub_mul,map_sub]
    rw [he] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left (averagedPathFineScore_error U W l i)
      (by positivity)).trans_eq (by dsimp [K];ring))
  have he : C (average (fun i=>(quaternion (path U l i*(path W l i)⁻¹)).im*quaternion (b i)))-
      C (average (fun i=>averagedPathFineScore U W l i*quaternion (b i)))=
      (1/16:ℝ)*∑i,(C ((quaternion (path U l i*(path W l i)⁻¹)).im*quaternion (b i))-
        C (averagedPathFineScore U W l i*quaternion (b i))) := by
    simp only [clm_average,sum_sub_distrib,mul_sub]
  unfold cellFirstResponse
  rw [←hqeq]
  change |C _-C _|≤K*θ*_
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/16)]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)).trans
  have h:=sum_le_sum (s:=univ) (fun i _=>hp i)
  rw [←mul_sum] at h
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans (by
    have h0 : 0≤K*θ*(∑i,(pathBudget (fun e=>‖quaternion (U e)-quaternion (W e)‖) l i)^2):=by dsimp [K];positivity
    change (1/16:ℝ)*(K*θ*_)≤K*θ*_
    linarith only [h0])

/-- The full actual normalized cell cost, with its original fine-link
response. Only the background paths are restricted; the fluctuating field
ranges over the entire group. -/
theorem cell_curved_comparison {n : ℕ} {s θ : ℝ} (hs : 0≤s) (hθ : θ≤1/16)
    (U W : Link 4 (doubleIndex n)→SU2) (V : SU2) (l : Link 4 n)
    (hW : ∀i,‖quaternion (path W l i*V⁻¹)-1‖≤θ) :
    |relativeKernelCost s (mean U l) V-relativeKernelCost s (mean W l) V-
      cellFirstResponse s U W V l-
      relativeKernelCost s (average (fun i=>quaternion (path U l i*(path W l i)⁻¹))) 1+
      relativeKernelCost s 1 1|≤
      (2:ℝ)^75*(s+1)*θ*(∑i,(pathBudget (fun e=>‖quaternion (U e)-quaternion (W e)‖) l i)^2) := by
  let a:=fun i=>path U l i*(path W l i)⁻¹
  let b:=fun i=>path W l i*V⁻¹
  let K:=(2:ℝ)^60*(s+1)
  have hθ0 : 0≤θ:=(norm_nonneg _).trans (hW (fun _=>0))
  have h:=path_curved_comparison hs hθ a b hW
  have hm : average (fun i=>quaternion (a i)*quaternion (b i))=mean U l*quaternion V⁻¹ := by
    have he (i : SU2WilsonAveragedCurvature.PathIndex) : a i*b i=path U l i*V⁻¹:=by dsimp [a,b];group
    have heq (i : SU2WilsonAveragedCurvature.PathIndex) : quaternion (a i)*quaternion (b i)=
        quaternion (path U l i)*quaternion V⁻¹:=by rw [←quaternion_mul,he,quaternion_mul]
    simp only [heq,average_mul_const]
    rfl
  have hw : average (fun i=>quaternion (b i))=mean W l*quaternion V⁻¹ := by
    simp only [b,quaternion_mul]
    rw [average_mul_const]
    rfl
  rw [hm,hw,←relativeKernelCost_retained_frame,←relativeKernelCost_retained_frame] at h
  have hp (i : SU2WilsonAveragedCurvature.PathIndex) : ‖quaternion (a i)-1‖≤
      pathBudget (fun e=>‖quaternion (U e)-quaternion (W e)‖) l i := by
    rw [show a i=path U l i*(path W l i)⁻¹ from rfl,norm_relative_chord]
    have hd:=norm_word_difference (averagedPathPairs U W l i)
    rwa [(averagedPathPairs_values U W l i).1,(averagedPathPairs_values U W l i).2,averagedPathPairs_budget] at hd
  have hmass:=sum_le_sum (s:=univ) (fun i _=>pow_le_pow_left₀ (norm_nonneg _) (hp i) 2)
  have hc:=cell_score_contact hs hθ U W V l hW
  have he : relativeKernelCost s (mean U l) V-relativeKernelCost s (mean W l) V-
      cellFirstResponse s U W V l-relativeKernelCost s (average (fun i=>quaternion (a i))) 1+
      relativeKernelCost s 1 1=
      (relativeKernelCost s (mean U l) V-relativeKernelCost s (mean W l) V-
      relativeKernelCost s (average (fun i=>quaternion (a i))) 1+relativeKernelCost s 1 1-
      fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) (mean W l*quaternion V⁻¹)
        (average (fun i=>(quaternion (a i)).im*quaternion (b i))))+
      (fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) (mean W l*quaternion V⁻¹)
        (average (fun i=>(quaternion (a i)).im*quaternion (b i)))-cellFirstResponse s U W V l):=by ring
  change |relativeKernelCost s (mean U l) V-relativeKernelCost s (mean W l) V-
      cellFirstResponse s U W V l-relativeKernelCost s (average (fun i=>quaternion (a i))) 1+
      relativeKernelCost s 1 1|≤_
  rw [he]
  apply (abs_add_le _ _).trans ((add_le_add h hc).trans ?_)
  have hh:=mul_le_mul_of_nonneg_left hmass (by positivity : 0≤(2:ℝ)^74*(s+1)*θ)
  change (2:ℝ)^74*(s+1)*θ*(∑i,‖quaternion (a i)-1‖^2)+K*θ*_
    ≤(2:ℝ)^75*(s+1)*θ*_
  dsimp [K]
  have h0 : 0≤θ*(∑i,(pathBudget (fun e=>‖quaternion (U e)-quaternion (W e)‖) l i)^2):=by positivity
  nlinarith only [hh,h0,mul_nonneg hs h0]

open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonAveragedKernel SU2WilsonAveragedClassical
open SU2WilsonAveragedPaths SU2WilsonAveragedCurvature SU2WilsonAveragedNormalizerHessian
open WilsonActionTaylor StrongCouplingCrossing WilsonDyadicGeometry

theorem lattice_curved_comparison {n : ℕ} {s θ : ℝ} (hs : 0≤s) (hθ : θ≤1/16)
    (U W : Link 4 (doubleIndex n)→SU2) (V : Link 4 n→SU2)
    (hW : ∀l i,‖quaternion (path W l i*(V l)⁻¹)-1‖≤θ) :
    |∑l : Link 4 n,(relativeKernelCost s (mean U l) (V l)-relativeKernelCost s (mean W l) (V l)-
      cellFirstResponse s U W (V l) l-
      relativeKernelCost s (average (fun i=>quaternion (path U l i*(path W l i)⁻¹))) 1+
      relativeKernelCost s 1 1)|≤
      (2:ℝ)^87*(s+1)*θ*(∑e : Link 4 (doubleIndex n),‖quaternion (U e)-quaternion (W e)‖^2) := by
  have hθ0 : 0≤θ:=(norm_nonneg _).trans (hW (0,0) (fun _=>0))
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun l _=>cell_curved_comparison hs hθ U W (V l) l (hW l))).trans
  rw [←mul_sum]
  have hm:=sum_pathBudget_sq_le (fun e=>‖quaternion (U e)-quaternion (W e)‖)
  change (∑l : Link 4 n,∑i : SU2WilsonAveragedCurvature.PathIndex,
    (pathBudget (fun e=>‖quaternion (U e)-quaternion (W e)‖) l i)^2)≤
    2056*(∑e : Link 4 (doubleIndex n),‖quaternion (U e)-quaternion (W e)‖^2) at hm
  apply (mul_le_mul_of_nonneg_left hm (by positivity)).trans
  have h0 : 0≤(s+1)*θ*(∑e : Link 4 (doubleIndex n),‖quaternion (U e)-quaternion (W e)‖^2):=by positivity
  nlinarith only [h0]

/-- Thermal normalization keeps the original kernel calibration
s=4*betaStart. The current coupling is only compared with betaStart. -/
theorem lattice_thermal_curved_comparison {n : ℕ} {βStart β p : ℝ}
    (hStart : 0≤βStart) (hβ : 1≤β) (hp : 0≤p) (hwindow : βStart≤2*β)
    (hsmall : 256*p^2≤β)
    (U W : Link 4 (doubleIndex n)→SU2) (V : Link 4 n→SU2)
    (hW : ∀l i,‖quaternion (path W l i*(V l)⁻¹)-1‖≤p/Real.sqrt β) :
    |∑l : Link 4 n,(relativeKernelCost (4*βStart) (mean U l) (V l)-
      relativeKernelCost (4*βStart) (mean W l) (V l)-cellFirstResponse (4*βStart) U W (V l) l-
      relativeKernelCost (4*βStart) (average (fun i=>quaternion (path U l i*(path W l i)⁻¹))) 1+
      relativeKernelCost (4*βStart) 1 1)|≤
      ((2:ℝ)^91*p/Real.sqrt β)*(∑e : Link 4 (doubleIndex n),β*‖quaternion (U e)-quaternion (W e)‖^2) := by
  have hβ0 : 0<β:=by linarith only [hβ]
  have hr : 0<Real.sqrt β:=Real.sqrt_pos.mpr hβ0
  have hrs : (Real.sqrt β)^2=β:=Real.sq_sqrt hβ0.le
  have hsmall' : p/Real.sqrt β≤(1/16:ℝ):=by
    apply (div_le_iff₀ hr).mpr
    nlinarith only [hsmall,hrs,hp,Real.sqrt_nonneg β]
  have hh:=lattice_curved_comparison (s:=4*βStart) (mul_nonneg (by norm_num : (0:ℝ)≤4) hStart) hsmall' U W V hW
  apply hh.trans
  rw [←mul_sum]
  have h0 : 0≤(p/Real.sqrt β)*(∑e : Link 4 (doubleIndex n),‖quaternion (U e)-quaternion (W e)‖^2):=by positivity
  have hc : 4*βStart+1≤16*β:=by linarith only [hwindow,hβ]
  have hm:=mul_le_mul_of_nonneg_right hc h0
  convert! mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ)≤2^87) using 1 <;> ring
end Mettapedia.QuantumTheory.YangMills.WilsonKernelCurvedComparison
