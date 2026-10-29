/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.GibbsInfluence

/-!
# Spatial covariance from differential Gibbs influences

A nonnegative mixed-Hessian majorant controls the derivatives of actual
single-site conditional expectations. If its exponentially weighted column
sums, divided by the convexity constant, are bounded by `κ < 1`, summing the
exact covariance decrements gives spatial covariance decay. The random-scan
cardinality cancels from the final constant `1 / (c * (1-κ))`.

The integration law is the normalized density `exp(-H)` on a product of
three-dimensional balls. The theorem allows long-range interactions and
pseudometrics, including coincident coordinates. Exponential volume bounds
then control the covariance of a local source with an extensive remainder.
Integrating the exact mixed log-partition Hessian compares the normalized
source costs before and after adding that remainder, with no volume factor.
The weighted smallness hypothesis must be established for the Hamiltonian
and the integration domain used in an application.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Finset MeasureTheory Set
open scoped Classical Topology ContDiff InnerProductSpace
namespace Mettapedia.ProbabilityTheory.GibbsSpatialComparison
open LogConcave GibbsInfluence _root_.ProbabilityTheory ConditionalMoments
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma abs_le_geometric_decrements {a : ℕ→ℝ} {q B : ℝ}
    (hq : 0≤q) (hq1 : q<1) (hB : 0≤B) (ha : Filter.Tendsto a Filter.atTop (𝓝 0))
    (hd : ∀k,|a k-a (k+1)|≤B*q^k) : |a 0|≤B/(1-q) := by
  have he (n : ℕ) : |a 0|≤|a n|+B*(1-q^n)/(1-q) := by
    induction n with
    | zero=>simp
    | succ n ih=>
      have ht : |a n|≤|a (n+1)|+B*q^n := by
        calc
          _=|a (n+1)+(a n-a (n+1))|:=by congr 1;ring
          _≤|a (n+1)|+|a n-a (n+1)|:=abs_add_le _ _
          _≤_:=add_le_add le_rfl (hd n)
      apply ih.trans ((add_le_add ht le_rfl).trans_eq _)
      rw [pow_succ]
      field_simp [(by linarith : (1-q)≠0)]
      ring
  have hb (n : ℕ) : |a 0|≤|a n|+B/(1-q) := by
    apply (he n).trans (add_le_add le_rfl _)
    exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hq n]) (by linarith)
  have h:=ge_of_tendsto (ha.abs.add_const (B/(1-q))) (Filter.Eventually.of_forall hb)
  simpa only [abs_zero,zero_add] using h

lemma covariance_iterate_tendsto_zero {r c : ℝ} (hr : 0<r) (hc : 0<c)
    (H F G : Configuration ι→ℝ) (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (hcurv : ∀x,‖x‖≤2*r→∀w,c*(∑k,‖w k‖^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (L : ι→ℝ) (hL : ∀i,0≤L i) {q : ℝ} (hq : 0≤q) (hq1 : q<1)
    (hgrad : ∀k,Controls r ((heatBath r H)^[k] F) (fun j=>q^k*L j)) :
    Filter.Tendsto (fun k=>covariance ((heatBath r H)^[k] F) G (law r H)) Filter.atTop (𝓝 0) := by
  have :=law_probability hr H hH.continuous
  let D : ℝ:=((∑i,L i^2)/c)*variance G (law r H)
  have hD : 0≤D:=mul_nonneg (div_nonneg (sum_nonneg (fun i _=>sq_nonneg _)) hc.le) (variance_nonneg _ _)
  have hb (k : ℕ) : |covariance ((heatBath r H)^[k] F) G (law r H)|≤Real.sqrt D*q^k := by
    have hFk:=contDiff_heatBath_iterate hr H F hH hF k
    have hv:=variance_le_budget hr hc H _ hH hFk hcurv (fun j=>q^k*L j)
      (fun j=>mul_nonneg (pow_nonneg hq k) (hL j)) (hgrad k)
    have hs:=covariance_sq_le_variance_mul (memLp_law r H _ hFk.continuous 2)
      (memLp_law r H G hG.continuous 2)
    have hm:=mul_le_mul_of_nonneg_right hv (variance_nonneg G (law r H))
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hq k))).mp
    rw [sq_abs,mul_pow,Real.sq_sqrt hD]
    apply hs.trans (hm.trans_eq _)
    dsimp only [D]
    simp only [mul_pow,←mul_sum]
    ring
  have hp:=tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1
  have hlim : Filter.Tendsto (fun k=>Real.sqrt D*q^k) Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using hp.const_mul (Real.sqrt D)
  have hh:=squeeze_zero (fun k=>abs_nonneg _) hb hlim
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr hh

/-- Differential influences control the complete covariance under the actual
normalized Gibbs law; the random-scan cardinality cancels exactly. -/
theorem covariance_le_majorant [Nonempty ι] {r c κ : ℝ} (hr : 0<r) (hc : 0<c)
    (hκ : 0≤κ) (hκ1 : κ<1)
    (H F G : Configuration ι→ℝ) (hH : ContDiff ℝ 3 H) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (hcurv : ∀x,‖x‖≤2*r→∀w,c*(∑k,‖w k‖^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (M : ι→ι→ℝ) (hM : ∀i j,0≤M i j) (hMdiag : ∀i,M i i=0)
    (hHess : ∀i j,i≠j→∀x,‖x‖≤2*r→∀u v : Block,
      |fderiv ℝ (fderiv ℝ H) x (Pi.single i u) (Pi.single j v)|≤M i j*‖u‖*‖v‖)
    (L K : ι→ℝ) (hL : ∀i,0≤L i) (hK : ∀i,0≤K i)
    (hFgrad : Controls r F L) (hGgrad : Controls r G K)
    (hML : ∀j,∑i,M i j/c*L i≤κ*L j) :
    |covariance F G (law r H)|≤(∑i,L i*K i)/(c*(1-κ)) := by
  have hH2 : ContDiff ℝ 2 H:=hH.of_le (by norm_num)
  have hq:=relaxation_nonneg (ι:=ι) hκ
  have hq1:=relaxation_lt_one (ι:=ι) hκ1
  let q:=relaxation (ι:=ι) κ
  let B:=(Fintype.card ι : ℝ)⁻¹*(∑i,L i*K i)/c
  have hB : 0≤B:=div_nonneg (mul_nonneg (by positivity) (sum_nonneg (fun i _=>mul_nonneg (hL i) (hK i)))) hc.le
  have hgrad:=heatBath_iterate_controls hr hc H F hH hF hcurv M hM hMdiag hHess L hL hFgrad hq hML
  have hlim:=covariance_iterate_tendsto_zero hr hc H F G hH2 hF hG hcurv L hL hq hq1 hgrad
  have hd (k : ℕ) : |covariance ((heatBath r H)^[k] F) G (law r H)-
      covariance ((heatBath r H)^[k+1] F) G (law r H)|≤B*q^k := by
    rw [Function.iterate_succ_apply']
    have h:=covariance_heatBath_decrement_le hr hc H _ G hH2
      (contDiff_heatBath_iterate hr H F hH2 hF k) hG hcurv (fun j=>q^k*L j) K
      (fun j=>mul_nonneg (pow_nonneg hq k) (hL j)) hK (hgrad k) hGgrad
    apply h.trans_eq
    dsimp only [B]
    simp only [mul_assoc,←mul_sum]
    ring
  have h:=abs_le_geometric_decrements hq hq1 hB hlim hd
  change |covariance F G (law r H)|≤_ at h
  apply h.trans_eq
  have hN : (Fintype.card ι : ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  have hqe : 1-relaxation (ι:=ι) κ=(1-κ)/(Fintype.card ι : ℝ) := by
    unfold relaxation
    field_simp [hN]
    ring
  change B/(1-relaxation (ι:=ι) κ)=_
  rw [hqe]
  dsimp only [B]
  field_simp


section Spatial
variable {X : Type*} [PseudoMetricSpace X]

def envelope (x : ι→X) (η : ℝ) (L : ι→ℝ) (i : ι) : ℝ :=
  ∑a,Real.exp (-η*dist (x i) (x a))*L a

omit [DecidableEq ι] in
lemma envelope_nonneg (x : ι→X) (η : ℝ) (L : ι→ℝ) (hL : ∀i,0≤L i) (i : ι) :
    0≤envelope x η L i := sum_nonneg (fun a _=>mul_nonneg (Real.exp_nonneg _) (hL a))

omit [DecidableEq ι] in
lemma le_envelope (x : ι→X) (η : ℝ) (L : ι→ℝ) (hL : ∀i,0≤L i) (i : ι) :
    L i≤envelope x η L i := by
  have h:=Finset.single_le_sum (f:=fun a=>Real.exp (-η*dist (x i) (x a))*L a)
    (fun a _=>mul_nonneg (Real.exp_nonneg _) (hL a)) (Finset.mem_univ i)
  change L i≤∑a,Real.exp (-η*dist (x i) (x a))*L a
  simpa only [dist_self,mul_zero,Real.exp_zero,one_mul] using h

omit [DecidableEq ι] in
lemma envelope_majorant {c η κ : ℝ} (hc : 0<c) (hη : 0≤η)
    (x : ι→X) (M : ι→ι→ℝ) (hM : ∀i j,0≤M i j)
    (hrow : ∀j,∑i,Real.exp (η*dist (x j) (x i))*(M i j/c)≤κ)
    (L : ι→ℝ) (hL : ∀i,0≤L i) :
    ∀j,∑i,M i j/c*envelope x η L i≤κ*envelope x η L j := by
  intro j
  have he (i a : ι) : Real.exp (-η*dist (x i) (x a))≤
      Real.exp (η*dist (x j) (x i))*Real.exp (-η*dist (x j) (x a)) := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h:=mul_le_mul_of_nonneg_left (dist_triangle (x j) (x i) (x a)) hη
    linarith
  calc
    _=∑a,∑i,M i j/c*(Real.exp (-η*dist (x i) (x a))*L a) := by
      simp only [envelope,mul_sum]
      rw [sum_comm]
    _≤∑a,(∑i,Real.exp (η*dist (x j) (x i))*(M i j/c))*
        (Real.exp (-η*dist (x j) (x a))*L a) := by
      apply sum_le_sum
      intro a _
      rw [sum_mul]
      apply sum_le_sum
      intro i _
      have h:=mul_le_mul_of_nonneg_right (he i a) (hL a)
      have hh:=mul_le_mul_of_nonneg_left h (div_nonneg (hM i j) hc.le)
      exact hh.trans_eq (by ring)
    _≤∑a,κ*(Real.exp (-η*dist (x j) (x a))*L a) :=
      sum_le_sum (fun a _=>mul_le_mul_of_nonneg_right (hrow j) (mul_nonneg (Real.exp_nonneg _) (hL a)))
    _=κ*envelope x η L j := by rw [envelope,mul_sum]

/-- Exponentially weighted Hessian influences give exponential covariance
locality without a finite-range or number-of-sites factor. -/
theorem covariance_spatial_le [Nonempty ι] {r c η κ : ℝ}
    (hr : 0<r) (hc : 0<c) (hη : 0≤η) (hκ : 0≤κ) (hκ1 : κ<1)
    (x : ι→X) (H F G : Configuration ι→ℝ) (hH : ContDiff ℝ 3 H)
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (hcurv : ∀y,‖y‖≤2*r→∀w,c*(∑k,‖w k‖^2)≤fderiv ℝ (fderiv ℝ H) y w w)
    (M : ι→ι→ℝ) (hM : ∀i j,0≤M i j) (hMdiag : ∀i,M i i=0)
    (hHess : ∀i j,i≠j→∀y,‖y‖≤2*r→∀u v : Block,
      |fderiv ℝ (fderiv ℝ H) y (Pi.single i u) (Pi.single j v)|≤M i j*‖u‖*‖v‖)
    (hrow : ∀j,∑i,Real.exp (η*dist (x j) (x i))*(M i j/c)≤κ)
    (L K : ι→ℝ) (hL : ∀i,0≤L i) (hK : ∀i,0≤K i)
    (hFgrad : Controls r F L) (hGgrad : Controls r G K) :
    |covariance F G (law r H)|≤
      (∑j,∑i,Real.exp (-η*dist (x j) (x i))*L i*K j)/(c*(1-κ)) := by
  have h:=covariance_le_majorant hr hc hκ hκ1 H F G hH hF hG hcurv M hM hMdiag hHess
    (envelope x η L) K (envelope_nonneg x η L hL) hK
    (controls_mono F L _ hFgrad (le_envelope x η L hL)) hGgrad
    (envelope_majorant hc hη x M hM hrow L hL)
  simpa only [envelope,sum_mul] using h

/-- A source's response to an extensive perturbation costs its own derivative
mass when the spatial exponential volume is uniformly bounded. -/
theorem covariance_extensive_le [Nonempty ι] {r c η κ ε V : ℝ}
    (hr : 0<r) (hc : 0<c) (hη : 0≤η) (hκ : 0≤κ) (hκ1 : κ<1)
    (hε : 0≤ε)
    (x : ι→X) (hvol : ∀i,∑j,Real.exp (-η*dist (x j) (x i))≤V)
    (H F G : Configuration ι→ℝ) (hH : ContDiff ℝ 3 H)
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (hcurv : ∀y,‖y‖≤2*r→∀w,c*(∑k,‖w k‖^2)≤fderiv ℝ (fderiv ℝ H) y w w)
    (M : ι→ι→ℝ) (hM : ∀i j,0≤M i j) (hMdiag : ∀i,M i i=0)
    (hHess : ∀i j,i≠j→∀y,‖y‖≤2*r→∀u v : Block,
      |fderiv ℝ (fderiv ℝ H) y (Pi.single i u) (Pi.single j v)|≤M i j*‖u‖*‖v‖)
    (hrow : ∀j,∑i,Real.exp (η*dist (x j) (x i))*(M i j/c)≤κ)
    (L : ι→ℝ) (hL : ∀i,0≤L i)
    (hFgrad : Controls r F L) (hGgrad : Controls r G (fun _=>ε)) :
    |covariance F G (law r H)|≤ε*V*(∑i,L i)/(c*(1-κ)) := by
  have h:=covariance_spatial_le hr hc hη hκ hκ1 x H F G hH hF hG hcurv M hM hMdiag hHess hrow
    L (fun _=>ε) hL (fun _=>hε) hFgrad hGgrad
  apply h.trans (div_le_div_of_nonneg_right _ (mul_nonneg hc.le (by linarith)))
  rw [sum_comm]
  calc
    _=∑i,L i*ε*(∑j,Real.exp (-η*dist (x j) (x i))) := by
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _≤∑i,L i*ε*V := sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hvol i) (mul_nonneg (hL i) hε))
    _=_ := by rw [←sum_mul,←sum_mul];ring

end Spatial


/-! ## Local source comparison under an extensive nonlinear perturbation -/

open ContinuousLinearMap

def perturbedHamiltonian (H R F : Configuration ι→ℝ) (p : ℝ×ℝ) (a : Configuration ι) : ℝ :=
  H a+p.1*R a-p.2*F a

def freeEnergy (r : ℝ) (H : Configuration ι→ℝ) : ℝ :=
  -Real.log (∫a in Metric.ball 0 r,Real.exp (-H a))

def sourceCost (r : ℝ) (H F : Configuration ι→ℝ) : ℝ:=freeEnergy r H-freeEnergy r (H-F)

omit [DecidableEq ι] in
lemma sourceCost_eq_log_moment {r : ℝ} (hr : 0<r) (H F : Configuration ι→ℝ)
    (hH : Continuous H) (hF : Continuous F) :
    sourceCost r H F=Real.log (∫a,Real.exp (F a) ∂law r H) := by
  have hZH : 0<∫a in Metric.ball 0 r,Real.exp (-H a) := by
    rw [←volume_restrict_closedBall_eq_ball (0 : Configuration ι) hr.ne']
    exact closedBall_partition_pos H hH hr
  have hZF : 0<∫a in Metric.ball 0 r,Real.exp (-(H-F) a) := by
    rw [←volume_restrict_closedBall_eq_ball (0 : Configuration ι) hr.ne']
    exact closedBall_partition_pos (H-F) (hH.sub hF) hr
  have he : (fun a=>Real.exp (F a)*Real.exp (-H a))=(fun a=>Real.exp (-(H-F) a)) := by
    funext a
    rw [←Real.exp_add]
    congr 1
    simp only [Pi.sub_apply]
    ring
  rw [law,integral_tilted_neg,he,Real.log_div hZF.ne' hZH.ne']
  unfold sourceCost freeEnergy
  ring

omit [DecidableEq ι] in
private lemma contDiff_perturbedHamiltonian (H R F : Configuration ι→ℝ)
    (hH : ContDiff ℝ 2 H) (hR : ContDiff ℝ 2 R) (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 2 (fun p : (ℝ×ℝ)×Configuration ι=>perturbedHamiltonian H R F p.1 p.2) := by
  unfold perturbedHamiltonian
  exact ((hH.comp contDiff_snd).add ((contDiff_fst.fst).mul (hR.comp contDiff_snd))).sub
    ((contDiff_fst.snd).mul (hF.comp contDiff_snd))

omit [DecidableEq ι] in
private lemma fderiv_perturbedHamiltonian_parameter (H R F : Configuration ι→ℝ)
    (hH : ContDiff ℝ 2 H) (hR : ContDiff ℝ 2 R) (hF : ContDiff ℝ 2 F)
    (p w : ℝ×ℝ) (a : Configuration ι) :
    fderiv ℝ (fun z : (ℝ×ℝ)×Configuration ι=>perturbedHamiltonian H R F z.1 z.2) (p,a) (w,0)=
      w.1*R a-w.2*F a := by
  let X : ((ℝ×ℝ)×Configuration ι)→L[ℝ]Configuration ι:=snd ℝ _ _
  let U : ((ℝ×ℝ)×Configuration ι)→L[ℝ]ℝ:=(fst ℝ ℝ ℝ).comp (fst ℝ _ _)
  let V : ((ℝ×ℝ)×Configuration ι)→L[ℝ]ℝ:=(snd ℝ ℝ ℝ).comp (fst ℝ _ _)
  have hX : HasFDerivAt (fun z : (ℝ×ℝ)×Configuration ι=>z.2) X (p,a) := X.hasFDerivAt
  have hU : HasFDerivAt (fun z : (ℝ×ℝ)×Configuration ι=>z.1.1) U (p,a) := U.hasFDerivAt
  have hV : HasFDerivAt (fun z : (ℝ×ℝ)×Configuration ι=>z.1.2) V (p,a) := V.hasFDerivAt
  have hH':=((hH.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp (p,a) hX)
  have hR':=((hR.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp (p,a) hX)
  have hF':=((hF.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp (p,a) hX)
  have hd:=congrArg (fun L=>L (w,0)) ((hH'.add (hU.mul hR')).sub (hV.mul hF')).fderiv
  change fderiv ℝ (fun z : (ℝ×ℝ)×Configuration ι=>perturbedHamiltonian H R F z.1 z.2) (p,a) (w,0)=_ at hd
  simp only [X,U,V,comp_apply,add_apply,sub_apply,smul_apply,smul_eq_mul] at hd
  change fderiv ℝ (fun z : (ℝ×ℝ)×Configuration ι=>perturbedHamiltonian H R F z.1 z.2) (p,a) (w,0)=
    fderiv ℝ H a 0+(p.1*fderiv ℝ R a 0+R a*w.1)-(p.2*fderiv ℝ F a 0+F a*w.2) at hd
  simpa only [map_zero,mul_zero,zero_add,mul_comm] using hd

omit [DecidableEq ι] in
private lemma hessian_perturbedHamiltonian_parameters (H R F : Configuration ι→ℝ)
    (hH : ContDiff ℝ 2 H) (hR : ContDiff ℝ 2 R) (hF : ContDiff ℝ 2 F)
    (p u v : ℝ×ℝ) (a : Configuration ι) :
    fderiv ℝ (fderiv ℝ (fun z : (ℝ×ℝ)×Configuration ι=>perturbedHamiltonian H R F z.1 z.2))
      (p,a) (u,0) (v,0)=0 := by
  let K : ((ℝ×ℝ)×Configuration ι)→ℝ:=fun z=>perturbedHamiltonian H R F z.1 z.2
  let P : (ℝ×ℝ)→L[ℝ]((ℝ×ℝ)×Configuration ι):=(ContinuousLinearMap.id ℝ _).prod 0
  have hK:=contDiff_perturbedHamiltonian H R F hH hR hF
  have hD : ContDiff ℝ 1 (fderiv ℝ K):=hK.fderiv_right (by norm_num)
  have hp : HasFDerivAt (fun z : ℝ×ℝ=>(z,a)) P p:=
    (hasFDerivAt_id p).prodMk (hasFDerivAt_const a p)
  have hd:=congrArg (fun L=>L u)
    (((hD.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp p hp).clm_apply
      (hasFDerivAt_const (v,0) p)).fderiv
  have he : (fun z : ℝ×ℝ=>fderiv ℝ K (z,a) (v,0))=(fun _=>v.1*R a-v.2*F a):=
    funext (fun z=>fderiv_perturbedHamiltonian_parameter H R F hH hR hF z v a)
  change fderiv ℝ (fun z : ℝ×ℝ=>fderiv ℝ K (z,a) (v,0)) p u=_ at hd
  rw [he] at hd
  simp only [fderiv_const_apply] at hd
  simpa only [P,smul_apply,add_apply,comp_apply,flip_apply,ContinuousLinearMap.prod_apply,ContinuousLinearMap.id_apply,
    zero_apply,map_zero,add_zero,zero_add] using hd.symm

omit [DecidableEq ι] in
lemma contDiff_freeEnergy_perturbedHamiltonian {r : ℝ} (hr : 0<r) (H R F : Configuration ι→ℝ)
    (hH : ContDiff ℝ 2 H) (hR : ContDiff ℝ 2 R) (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 2 (fun p : ℝ×ℝ=>freeEnergy r (perturbedHamiltonian H R F p)) := by
  let K : ((ℝ×ℝ)×Configuration ι)→ℝ:=fun z=>perturbedHamiltonian H R F z.1 z.2
  have hK:=contDiff_perturbedHamiltonian H R F hH hR hF
  have hz (p : ℝ×ℝ) : 0<∫a in Metric.closedBall 0 r,Real.exp (-K (p,a)) :=
    closedBall_partition_pos _ (hK.continuous.comp (continuous_const.prodMk continuous_id)) hr
  have h:=((contDiff_two_integral_compact _ hK.neg.exp (isCompact_closedBall _ r)).log
    (fun p=>(hz p).ne')).neg
  simpa only [K,freeEnergy,volume_restrict_closedBall_eq_ball (0 : Configuration ι) hr.ne'] using h

lemma hessian_freeEnergy_perturbedHamiltonian {r : ℝ} (hr : 0<r) (H R F : Configuration ι→ℝ)
    (hH : ContDiff ℝ 2 H) (hR : ContDiff ℝ 2 R) (hF : ContDiff ℝ 2 F) (p : ℝ×ℝ) :
    fderiv ℝ (fderiv ℝ (fun z : ℝ×ℝ=>freeEnergy r (perturbedHamiltonian H R F z))) p (1,0) (0,1)=
      covariance R F (law r (perturbedHamiltonian H R F p)) := by
  let K : ((ℝ×ℝ)×Configuration ι)→ℝ:=fun z=>perturbedHamiltonian H R F z.1 z.2
  have hK:=contDiff_perturbedHamiltonian H R F hH hR hF
  have hz (p : ℝ×ℝ) : 0<∫a in Metric.closedBall 0 r,Real.exp (-K (p,a)) :=
    closedBall_partition_pos _ (hK.continuous.comp (continuous_const.prodMk continuous_id)) hr
  have h:=covariance_score_eq_hessian_sub_marginal K hK (isCompact_closedBall _ r) hz p (1,0) (0,1)
  have h1 (a : Configuration ι) : fderiv ℝ K (p,a) ((1,0),0)=R a:=by
    simpa only [one_mul,zero_mul,sub_zero] using fderiv_perturbedHamiltonian_parameter H R F hH hR hF p (1,0) a
  have h2 (a : Configuration ι) : fderiv ℝ K (p,a) ((0,1),0)=-F a:=by
    simpa only [one_mul,zero_mul,zero_sub] using fderiv_perturbedHamiltonian_parameter H R F hH hR hF p (0,1) a
  have h0 (a : Configuration ι) : fderiv ℝ (fderiv ℝ K) (p,a) ((1,0),0) ((0,1),0)=0:=
    hessian_perturbedHamiltonian_parameters H R F hH hR hF p (1,0) (0,1) a
  simp only [h1,h2,h0,integral_zero,zero_sub,covariance_fun_neg_right,
    volume_restrict_closedBall_eq_ball (0 : Configuration ι) hr.ne'] at h
  change -covariance R F (law r (perturbedHamiltonian H R F p))=-_
    at h
  exact neg_injective h.symm


/-- The normalized logarithmic source cost is compared in the same volume.
The spatial covariance estimate charges only the source's derivative mass,
although the nonlinear remainder can involve every coordinate. -/
theorem sourceCost_perturbation_le {X : Type*} [PseudoMetricSpace X] [Nonempty ι]
    {r c η κ ε V : ℝ} (hr : 0<r) (hc : 0<c) (hη : 0≤η) (hκ : 0≤κ) (hκ1 : κ<1)
    (hε : 0≤ε)
    (x : ι→X) (hvol : ∀i,∑j,Real.exp (-η*dist (x j) (x i))≤V)
    (H R F : Configuration ι→ℝ) (hH : ContDiff ℝ 3 H)
    (hR : ContDiff ℝ 3 R) (hF : ContDiff ℝ 3 F)
    (M : ι→ι→ℝ) (hM : ∀i j,0≤M i j) (hMdiag : ∀i,M i i=0)
    (hrow : ∀j,∑i,Real.exp (η*dist (x j) (x i))*(M i j/c)≤κ)
    (hcurv : ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,∀y,‖y‖≤2*r→∀w,
      c*(∑k,‖w k‖^2)≤fderiv ℝ (fderiv ℝ (perturbedHamiltonian H R F (s,t))) y w w)
    (hHess : ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,∀i j,i≠j→∀y,‖y‖≤2*r→∀u v : Block,
      |fderiv ℝ (fderiv ℝ (perturbedHamiltonian H R F (s,t))) y (Pi.single i u) (Pi.single j v)|≤M i j*‖u‖*‖v‖)
    (L : ι→ℝ) (hL : ∀i,0≤L i)
    (hFgrad : Controls r F L) (hRgrad : Controls r R (fun _=>ε)) :
    |sourceCost r (H+R) F-sourceCost r H F|≤ε*V*(∑i,L i)/(c*(1-κ)) := by
  have hH2 : ContDiff ℝ 2 H:=hH.of_le (by norm_num)
  have hR2 : ContDiff ℝ 2 R:=hR.of_le (by norm_num)
  have hF2 : ContDiff ℝ 2 F:=hF.of_le (by norm_num)
  let g : (ℝ×ℝ)→ℝ:=fun p=>freeEnergy r (perturbedHamiltonian H R F p)
  have hg : ContDiff ℝ 2 g:=contDiff_freeEnergy_perturbedHamiltonian hr H R F hH2 hR2 hF2
  have hb (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      |fderiv ℝ (fderiv ℝ g) (s,t) (1,0) (0,1)|≤ε*V*(∑i,L i)/(c*(1-κ)) := by
    rw [hessian_freeEnergy_perturbedHamiltonian hr H R F hH2 hR2 hF2,covariance_comm R F]
    have hvar : ContDiff ℝ 3 (perturbedHamiltonian H R F (s,t)) :=
      (hH.add (contDiff_const.mul hR)).sub (contDiff_const.mul hF)
    exact covariance_extensive_le hr hc hη hκ hκ1 hε x hvol
      (perturbedHamiltonian H R F (s,t)) F R hvar hF2 hR2 (hcurv s hs t ht) M hM hMdiag
      (hHess s hs t ht) hrow L hL hFgrad hRgrad
  have h:=abs_four_point_increment_le g (0,0) (1,0) (0,1)
    (fun s hs t ht=>hg.contDiffAt) (by
      intro s hs t ht
      simpa only [Prod.smul_mk,smul_eq_mul,mul_one,mul_zero,Prod.mk_add_mk,zero_add,add_zero] using hb s hs t ht)
  simp only [Prod.mk_add_mk,zero_add,add_zero] at h
  change |g (1,1)-g (1,0)-g (0,1)+g (0,0)|≤_ at h
  have he00 : perturbedHamiltonian H R F (0,0)=H := by ext a;simp [perturbedHamiltonian]
  have he01 : perturbedHamiltonian H R F (0,1)=H-F := by ext a;simp [perturbedHamiltonian]
  have he10 : perturbedHamiltonian H R F (1,0)=H+R := by ext a;simp [perturbedHamiltonian]
  have he11 : perturbedHamiltonian H R F (1,1)=H+R-F := by ext a;simp [perturbedHamiltonian]
  dsimp only [g] at h
  rw [he00,he01,he10,he11] at h
  have he : sourceCost r (H+R) F-sourceCost r H F=
      -(freeEnergy r (H+R-F)-freeEnergy r (H+R)-freeEnergy r (H-F)+freeEnergy r H) := by
    unfold sourceCost
    ring
  rw [he,abs_neg]
  exact h

end Mettapedia.ProbabilityTheory.GibbsSpatialComparison
