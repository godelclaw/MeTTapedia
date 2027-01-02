/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonGeneratedNormalizerMoments
import Mettapedia.QuantumTheory.YangMills.WilsonKernelInputResponse
import Mettapedia.QuantumTheory.YangMills.WilsonKernelRadialKinetic

/-!
# Input-kernel Fisher cost under the first generated Wilson law

The actual normalized input score retains the derivative of its Haar
normalizer. Its one-row Fisher information is quadratic in the width at
a zero mean. On the annulus it is linear in the width plus a fixed radial
constant. Local physical curvature and the full first Wilson marginal's
source bound pay the exceptional means without conditioning onto a chart.
The positive excess above width times the actual squared mean derivative
has a coupling-independent source-marked price. The complete product score
retains all cross rows, whose integrals cancel exactly. Original-link
rotations have total row budget at most 129 times their squared amplitudes.

The source and both physical kernel widths are unchanged. The reference
index is not nonlinear integration depth. This concerns the next kernel's
input score averaged over its output, with the first generated prior kept
exactly. A fixed-retained-background reserve, prior-score cross terms,
coordinate contacts and the collar partition comparison remain open.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonGeneratedInputFisher
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel
open SU2WilsonAveragedHessian SU2WilsonAveragedNormalizerHessian SU2WilsonAveragedNormalizerExtraction
open WilsonKernelGlobalJets WilsonKernelInputResponse WilsonBlockElimination WilsonBoundaryResponse
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedPaths
open SU2WilsonAveragedCurvature SU2WilsonAveragedFiniteEnergy SU2WilsonAveragedBlock WilsonKineticReference WilsonKineticResponse

def rowFisher (s : ℝ) (q d : ℍ) : ℝ :=
  s^2*covariance volume (weight s q) (pairingMark d) (pairingMark d)

lemma rowFisher_nonneg (s : ℝ) (q d : ℍ) : 0≤rowFisher s q d :=
  mul_nonneg (sq_nonneg s) (covariance_self_nonneg volume _ _ (weight_pos s q))

private lemma ci {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X→ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma integral_rho_mark (s : ℝ) (q : ℍ) (F : C(SU2,ℝ)) :
    (∫v : SU2,rho s q v*F v)=expectation volume (weight s q) F := by
  simp only [rho,expectation]
  simp_rw [div_mul_eq_mul_div]
  rw [integral_div]
  rfl

/-- The complete score is exactly centered by differentiating the normalizer. -/
lemma centerScore_mean_zero (s : ℝ) (q d : ℍ) :
    (∫v : SU2,rho s q v*centerScore s q d v)=0 := by
  let F:=centered volume (weight s q) (pairingMark d)
  have he (v : SU2) : centerScore s q d v=s*F v := by
    rw [centerScore_eq]
    simp [F,centered,pairingMark]
  simp_rw [he,←mul_assoc,mul_comm (rho s q _) s,mul_assoc]
  rw [integral_const_mul,integral_rho_mark,expectation_centered volume _ _ (weight_pos s q),mul_zero]

/-- This is the square of the actual logarithmic input score, not a
quadratic surrogate for the kernel. -/
theorem centerScore_second_moment (s : ℝ) (q d : ℍ) :
    (∫v : SU2,rho s q v*(centerScore s q d v)^2)=rowFisher s q d := by
  let F:=centered volume (weight s q) (pairingMark d)
  have he (v : SU2) : centerScore s q d v=s*F v := by rw [centerScore_eq];simp [F,centered,pairingMark]
  have hh : covariance volume (weight s q) F F=
      expectation volume (weight s q) (F*F) := by
    rw [covariance,expectation_centered volume _ _ (weight_pos s q),zero_mul,sub_zero]
  have hc:=covariance_centered volume (weight s q) (pairingMark d) (pairingMark d) (weight_pos s q)
  change covariance volume (weight s q) F F=_ at hc
  simp_rw [he,mul_pow,←mul_assoc,mul_comm (rho s q _) (s^2),mul_assoc]
  rw [integral_const_mul]
  have hi : (∫v : SU2,rho s q v*(F v)^2)=expectation volume (weight s q) (F*F) := by
    simpa only [ContinuousMap.mul_apply,pow_two] using integral_rho_mark s q (F*F)
  rw [hi,←hh,hc]
  rfl

private lemma hasDerivAt_pairingMean (s : ℝ) (q d : ℍ) (t : ℝ) :
    HasDerivAt (fun r : ℝ=>s*expectation volume (weight s (q+r • d)) (pairingMark d))
      (rowFisher s (q+t • d) d) t := by
  have h:=hasDerivAt_expectation (volume : Measure SU2) (-s)
    (fun r=>weight s (q+r • d)) (fun _=>pairingMark d)
    (fun _=>pairingMark d) (fun _=>0) (continuous_weight_line s q d)
    (by change Continuous (fun z : ℝ×SU2=>pairing z.2 d);unfold pairing;fun_prop)
    (by change Continuous (fun z : ℝ×SU2=>pairing z.2 d);unfold pairing;fun_prop)
    continuous_const (hasDerivAt_weight_line s q d) (fun _ _=>hasDerivAt_const _ _) t (weight_pos _ _)
  convert! h.const_mul s using 1
  simp [rowFisher,expectation]
  ring

lemma logZ_line_second (s : ℝ) (q d : ℍ) :
    deriv (deriv (fun t : ℝ=>Real.log (Z s (q+t • d)))) 0=rowFisher s q d := by
  have he : (deriv (fun t : ℝ=>Real.log (Z s (q+t • d))))=
      fun t=>s*expectation volume (weight s (q+t • d)) (pairingMark d) := by
    funext t
    exact (hasDerivAt_logZ_line s q d t).deriv
  rw [he]
  simpa only [zero_smul,add_zero] using (hasDerivAt_pairingMean s q d 0).deriv


theorem rowFisher_global (s : ℝ) (q d : ℍ) :
    rowFisher s q d≤2*s^2*‖d‖^2 := by
  have h:=abs_covariance_le (volume : Measure SU2) (weight s q) (pairingMark d) (pairingMark d)
    (weight_pos s q) (norm_nonneg d) (norm_nonneg d)
    (fun v=>abs_pairing_le v d) (fun v=>abs_pairing_le v d)
  have hh:=mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (sq_nonneg s)
  exact hh.trans_eq (by ring)

/-- Away from zero means the full normalized input Fisher cost has linear
width, with a uniform radial correction. -/
theorem rowFisher_radial {s : ℝ} (hs : 0≤s) (q d : ℍ) (hr : (1/2:ℝ)≤‖q‖) :
    rowFisher s q d≤(s/‖q‖+416)*‖d‖^2 := by
  have hn : q≠0:=norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hr)
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ=>q+u • d) d t:=by
    simpa using ((hasDerivAt_id t).smul_const d).const_add q
  have hdd : deriv (deriv (fun u : ℝ=>q+u • d)) 0=0 := by
    have he : deriv (fun u : ℝ=>q+u • d)=fun _=>d:=funext (fun t=>(hd t).deriv)
    rw [he,deriv_const]
  have he:=WilsonKernelRadialKinetic.logZ_curve_second_split
    (f:=fun t : ℝ=>q+t • d) (by fun_prop) (x:=0) (by simpa using hn) s
  simp only [zero_smul,add_zero,(hd 0).deriv,hdd,inner_zero_right,add_zero] at he
  rw [logZ_line_second] at he
  let r:=‖q‖
  let z:=inner ℝ q d/r
  have hr0 : 0<r:=by change 1/2≤r at hr;linarith only [hr]
  have hz : z^2≤‖d‖^2 := by
    have hh:=abs_real_inner_le_norm q d
    have hh':=sq_le_sq₀ (abs_nonneg (inner ℝ q d)) (mul_nonneg (norm_nonneg q) (norm_nonneg d)) |>.mpr hh
    dsimp only [z,r]
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hr0)).mpr
    have hh2 : (inner ℝ q d)^2≤r^2*‖d‖^2:=by simpa only [sq_abs,mul_pow] using hh'
    simpa only [mul_comm] using hh2
  have hvar : s^2*radialVariance (s*r)≤416 := by
    have hh:=scaled_radialVariance_le (mul_nonneg hs hr0.le)
    have hr2 : (1/4:ℝ)≤r^2:=by change 1/2≤r at hr;nlinarith only [hr]
    have hvs:=radialVariance_nonneg (s*r)
    nlinarith only [hh,hr2,mul_nonneg (sq_nonneg s) hvs]
  have ha : s*SU2WilsonAveragedHessian.radialMean s r/r≤s/r:=by
    simpa only [mul_one] using div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (radialMean_le_one s r) hs) hr0.le
  have h1:=mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hz)
  have h2:=mul_le_mul_of_nonneg_right hvar (sq_nonneg z)
  change rowFisher s q d=(s*SU2WilsonAveragedHessian.radialMean s r/r)*‖d‖^2-
    (s*SU2WilsonAveragedHessian.radialMean s r/r-s^2*radialVariance (s*r))*z^2 at he
  nlinarith only [he,h1,h2,hz,mul_nonneg (div_nonneg hs hr0.le) (sq_nonneg z)]

/-- A convenient uniform annulus bound. -/
theorem rowFisher_regular {s : ℝ} (hs : 0≤s) (q d : ℍ) (hr : (1/2:ℝ)≤‖q‖) :
    rowFisher s q d≤(2*s+416)*‖d‖^2 := by
  have h:=rowFisher_radial hs q d hr
  have hdiv : s/‖q‖≤2*s:=by
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hr)).mpr
    have hh:=mul_le_mul_of_nonneg_left hr hs
    nlinarith only [hh]
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hdiv]) (sq_nonneg ‖d‖))

@[fun_prop] lemma continuous_rowFisher (s : ℝ) :
    Continuous (fun p : ℍ×ℍ=>rowFisher s p.1 p.2) := by
  let f:=fun q : ℍ=>Real.log (Z s q)
  have hf : ContDiff ℝ ω f:=
    (SU2WilsonAveragedStein.contDiff_Z s).log (fun q=>(Z_pos s q).ne')
  have hc:=((hf.fderiv_right (m:=ω) (by simp)).continuous_fderiv (by simp))
  change Continuous (fun p : ℍ×ℍ=>s^2*covariance volume (weight s p.1) (pairingMark p.2) (pairingMark p.2))
  simp_rw [←logZ_hessian]
  change Continuous (fun p : ℍ×ℍ=>fderiv ℝ (fderiv ℝ f) p.1 p.2 p.2)
  fun_prop

/-- The exceptional mean is paid by a local physical curvature square.
The expression on the right is continuous on the complete group field. -/
theorem rowFisher_curvature {s : ℝ} (hs : 0≤s) {n : ℕ}
    (U : Field (doubleIndex n)) (l : Link 4 n) (d : ℍ) :
    rowFisher s (mean U l) d≤
      (2*s+416+(2:ℝ)^19*s^2*(neighborhoodAction U l)^2)*‖d‖^2 := by
  by_cases hr : (1/2:ℝ)≤‖mean U l‖
  · have h:=rowFisher_regular hs (mean U l) d hr
    have he : 0≤(2:ℝ)^19*s^2*(neighborhoodAction U l)^2*‖d‖^2:=by positivity
    nlinarith only [h,he]
  · have hh:=WilsonKernelGlobalBudget.short_mean_witness U l (lt_of_not_ge hr)
    have hA:=neighborhoodAction_nonneg U l
    have hsq : (1:ℝ)≤262144*(neighborhoodAction U l)^2:=by nlinarith only [hh,hA]
    have hm:=mul_le_mul_of_nonneg_left hsq (mul_nonneg (sq_nonneg s) (sq_nonneg ‖d‖))
    have hg:=rowFisher_global s (mean U l) d
    have hz : 0≤(2*s+416)*‖d‖^2:=by positivity
    nlinarith only [hm,hg,hz]

def curvatureMomentPrice : ℝ :=
  (4*(256*WilsonGeneratedSourceEntry.entropy)^2+8)/
    WilsonGeneratedNormalizerMoments.curvatureRate^2

attribute [local irreducible] WilsonKineticResponse.sourceRate

lemma curvatureMomentPrice_pos : 0<curvatureMomentPrice := by
  unfold curvatureMomentPrice
  positivity [WilsonGeneratedNormalizerMoments.curvatureRate_pos]

def inputFisherPrice : ℝ :=432+(2:ℝ)^25*curvatureMomentPrice

lemma inputFisherPrice_pos : 0 < inputFisherPrice:=by
  unfold inputFisherPrice
  positivity [curvatureMomentPrice_pos]

private lemma continuous_localAction {n : ℕ} (l : Link 4 n) :
    Continuous (fun U : Field (doubleIndex n)=>neighborhoodAction U l) := by
  unfold neighborhoodAction
  apply continuous_finsetSum
  intro p _
  have hp : Continuous (fun U : Field (doubleIndex n) => holonomy (fun i => U (linkAt p i))) := by
    unfold holonomy
    fun_prop
  exact SU2WilsonBlockIntegration.potential.continuous.comp hp

/-- A local quadratic curvature envelope is integrated under the actual
first marginal, with the existing source slack and no chart restriction. -/
private theorem source_curvature_envelope {β s a b k : ℝ}
    (hβ : 0<β) (hs : 4*β≤s) (ha : 0≤a) (hb : 0≤b) (hk : 0≤k)
    (n j : ℕ) (l : Link 4 n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (F : C(Field (doubleIndex n),ℝ))
    (hF : ∀U,F U≤k*(a+b*β^2*(neighborhoodAction U l)^2)) :
    (∫U,Real.exp (sourceRate*β*energy j T U)*F U
      ∂fineLaw n (WilsonGeneratedSourceEntry.density n β s))≤
      (a+b*curvatureMomentPrice)*k*Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ)) := by
  let μ:=fineLaw n (WilsonGeneratedSourceEntry.density n β s)
  let : IsProbabilityMeasure μ:=isProbabilityMeasure_normalizedLaw volume _
    (WilsonGeneratedSourceEntry.density_pos n β s)
  let G:=fun U : Field (doubleIndex n)=>Real.exp (sourceRate*β*energy j T U)
  let A:=fun U : Field (doubleIndex n)=>neighborhoodAction U l
  have hG : Continuous G:=by dsimp only [G];fun_prop
  have hA : Continuous A:=continuous_localAction l
  have hGP:=CompactTransferGap.IntegralKernel.integrable_continuous_fun μ hG
  have hAP:=CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (hG.mul (hA.pow 2))
  have hp (U : Field (doubleIndex n)) : G U*F U≤k*(a*G U+b*β^2*(G U*(A U)^2)) := by
    have h:=mul_le_mul_of_nonneg_left (hF U) (show 0≤G U from (Real.exp_pos _).le)
    change G U*F U≤G U*(k*(a+b*β^2*(A U)^2)) at h
    nlinarith only [h]
  have hi:=integral_mono
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (hG.mul F.continuous))
    (((hGP.const_mul a).add (hAP.const_mul (b*β^2))).const_mul k) hp
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul,integral_add (hGP.const_mul _) (hAP.const_mul _),
    integral_const_mul,integral_const_mul] at hi
  simp only [Pi.mul_apply,Pi.pow_apply] at hi
  have hsource : (∫U,G U ∂μ)≤Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ)) := by
    have hGP2 : Integrable (fun U : Field (doubleIndex n)=>
        Real.exp ((2*sourceRate)*β*energy j T U)) μ:=
      CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (by fun_prop)
    have hm : (∫U,G U ∂μ)≤∫U,Real.exp ((2*sourceRate)*β*energy j T U) ∂μ:=by
      apply integral_mono hGP hGP2
      intro U
      apply Real.exp_le_exp.mpr
      have hpos:=mul_nonneg (mul_nonneg sourceRate_pos.le hβ.le) (energy_nonneg j T U)
      linarith only [hpos]
    exact hm.trans (WilsonGeneratedSourceEntry.short_source n j hβ hs T)
  have hmoment : (∫U,G U*(A U)^2 ∂μ)≤
      (curvatureMomentPrice/β^2)*Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ)) := by
    have h:=WilsonGeneratedNormalizerMoments.source_neighborhood_square n j hβ hs l T
    convert h using 1
    unfold curvatureMomentPrice
    simp only [mul_pow,div_div]
  have hsum:=add_le_add (mul_le_mul_of_nonneg_left hsource ha)
    (mul_le_mul_of_nonneg_left hmoment (mul_nonneg hb (sq_nonneg β)))
  have hh:=mul_le_mul_of_nonneg_left hsum hk
  have heq : a*Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ))+
      b*β^2*((curvatureMomentPrice/β^2)*Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ)))=
      (a+b*curvatureMomentPrice)*Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ)) := by
    field_simp [hβ.ne']
  rw [heq] at hh
  exact hi.trans (by convert hh using 1; ring)

/-- A complete-group, source-marked input Fisher estimate under the actual
first generated Wilson marginal. The bound includes the zero-mean region. -/
theorem source_rowFisher {β s u b : ℝ} (hβ : 1≤β) (hs : 4*β≤s)
    (hu : 0≤u) (huβ : u≤8*β) (hb : 0≤b)
    (n j : ℕ) (l : Link 4 n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (D : C(Field (doubleIndex n),ℍ)) (hD : ∀U,‖D U‖^2≤b) :
    (∫U,Real.exp (sourceRate*β*energy j T U)*rowFisher u (mean U l) (D U)
      ∂fineLaw n (WilsonGeneratedSourceEntry.density n β s))≤
      inputFisherPrice*β*b*Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ)) := by
  have hβ0 : 0<β:=by linarith only [hβ]
  have hu2:=pow_le_pow_left₀ hu huβ 2
  have hp (U : Field (doubleIndex n)) : rowFisher u (mean U l) (D U)≤
      b*(432*β+(2:ℝ)^25*β^2*(neighborhoodAction U l)^2) := by
    have h:=rowFisher_curvature hu U l (D U)
    have hz : 0≤2*u+416+(2:ℝ)^19*u^2*(neighborhoodAction U l)^2:=by positivity
    have hd:=mul_le_mul_of_nonneg_left (hD U) hz
    have hq:=mul_le_mul_of_nonneg_right hu2 (sq_nonneg (neighborhoodAction U l))
    have hc : 2*u+416+(2:ℝ)^19*u^2*(neighborhoodAction U l)^2≤
        432*β+(2:ℝ)^25*β^2*(neighborhoodAction U l)^2 := by nlinarith only [hq,huβ,hβ]
    exact (h.trans hd).trans (by convert mul_le_mul_of_nonneg_right hc hb using 1; ring)
  have h:=source_curvature_envelope hβ0 hs (by positivity : 0≤432*β)
    (by norm_num : (0:ℝ)≤2^25) hb n j l T
    ⟨fun U=>rowFisher u (mean U l) (D U),by fun_prop⟩ hp
  have hc : 432*β+(2:ℝ)^25*curvatureMomentPrice≤ inputFisherPrice*β := by
    unfold inputFisherPrice
    have hh:=mul_le_mul_of_nonneg_left hβ (show 0≤(2:ℝ)^25*curvatureMomentPrice by positivity [curvatureMomentPrice_pos])
    nlinarith only [hh]
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hb) (Real.exp_pos _).le)

section Product
variable {ι : Type} [Fintype ι] [DecidableEq ι]
open WilsonGeneratedFisher

private lemma product_one_mark (s : ℝ) (q : ι→ℍ) (i : ι) (F : C(SU2,ℝ)) :
    (∫v : ι→SU2,productDensity s q v*F (v i))=
      ∫v : SU2,rho s (q i) v*F v := by
  have he (v : ι→SU2) :
      (∏k,rho s (q k) (v k)*(if k=i then F (v k) else 1))=
        productDensity s q v*F (v i) := by
    rw [Finset.prod_mul_distrib]
    simp [productDensity]
  simp_rw [←he]
  rw [volume_pi,integral_fintype_prod_eq_prod
    (fun k (v : SU2)=>rho s (q k) v*(if k=i then F v else 1))
    (μ:=fun _ : ι=>(volume : Measure SU2))]
  rw [Finset.prod_eq_single i]
  · simp
  · intro k _ hk
    simp [hk,integral_rho]
  · simp

/-- Distinct normalized input-score rows have zero cross moment under
the complete product kernel. No cross term is discarded by an inequality. -/
lemma product_centerScore_pair (s : ℝ) (q d : ι→ℍ) (i j : ι) :
    (∫v : ι→SU2,productDensity s q v*
      (centerScore s (q i) (d i) (v i)*centerScore s (q j) (d j) (v j)))=
      if i=j then rowFisher s (q i) (d i) else 0 := by
  by_cases hij : i=j
  · subst j
    rw [ite_eq_left rfl]
    let F : C(SU2,ℝ):=⟨fun v=>(centerScore s (q i) (d i) v)^2,by unfold centerScore pairing;fun_prop⟩
    simpa only [F,ContinuousMap.coe_mk,pow_two] using
      (product_one_mark s q i F).trans (centerScore_second_moment s (q i) (d i))
  · rw [ite_eq_right hij]
    have he (v : ι→SU2) :
        (∏k,rho s (q k) (v k)*
          (if k=i then centerScore s (q i) (d i) (v k) else 1)*
          (if k=j then centerScore s (q j) (d j) (v k) else 1))=
        productDensity s q v*
          (centerScore s (q i) (d i) (v i)*centerScore s (q j) (d j) (v j)) := by
      rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
      simp [productDensity,mul_assoc]
    simp_rw [←he]
    rw [volume_pi,integral_fintype_prod_eq_prod
      (fun k (v : SU2)=>rho s (q k) v*
        (if k=i then centerScore s (q i) (d i) v else 1)*
        (if k=j then centerScore s (q j) (d j) v else 1))
      (μ:=fun _ : ι=>(volume : Measure SU2))]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [ite_eq_right hij,mul_one]
    exact centerScore_mean_zero s (q i) (d i)

def sumInputScore (s : ℝ) (q d : ι→ℍ) (v : ι→SU2) : ℝ :=
  ∑i,centerScore s (q i) (d i) (v i)

/-- Exact full product-kernel input Fisher identity, including all original
cross rows and the differentiated Haar normalizers. -/
theorem product_input_fisher (s : ℝ) (q d : ι→ℍ) :
    (∫v : ι→SU2,productDensity s q v*(sumInputScore s q d v)^2)=
      ∑i,rowFisher s (q i) (d i) := by
  have he (v : ι→SU2) : productDensity s q v*(sumInputScore s q d v)^2=
      ∑i,∑j,productDensity s q v*
        (centerScore s (q i) (d i) (v i)*centerScore s (q j) (d j) (v j)) := by
    simp only [sumInputScore,pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
  have hi (i j : ι) : Integrable (fun v : ι→SU2=>productDensity s q v*
      (centerScore s (q i) (d i) (v i)*centerScore s (q j) (d j) (v j))) volume :=
    ci volume (by unfold productDensity centerScore rho weight pairing;fun_prop)
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hi i j))]
  simp_rw [integral_finsetSum _ (fun j _=>hi _ j),product_centerScore_pair]
  simp

end Product

@[fun_prop] lemma continuous_centerScore_all (s : ℝ) :
    Continuous (fun p : (ℍ×ℍ)×SU2=>centerScore s p.1.1 p.1.2 p.2) := by
  have hc:=((SU2WilsonAveragedStein.contDiff_Z s).log (fun q=>(Z_pos s q).ne')).continuous_fderiv (by simp)
  unfold centerScore pairing
  fun_prop

@[fun_prop] lemma continuous_sumInputScore {ι : Type} [Fintype ι] (s : ℝ) :
    Continuous (fun p : ((ι→ℍ)×(ι→ℍ))×(ι→SU2)=>sumInputScore s p.1.1 p.1.2 p.2) := by
  unfold sumInputScore
  apply continuous_finsetSum
  intro i _
  have hp : Continuous (fun p : ((ι→ℍ)×(ι→ℍ))×(ι→SU2)=>((p.1.1 i,p.1.2 i),p.2 i)) := by fun_prop
  have h := (continuous_centerScore_all s).comp hp
  exact h

/-- Exact identification of the complete input score in the actual next
joint law. The product calculation retains every cross row. -/
theorem joint_input_fisher_identity (n : ℕ) (u : ℝ)
    (W : C(Field (doubleIndex n),ℝ)) (hW : ∀U,0<W U)
    (G : C(Field (doubleIndex n),ℝ)) (D : C(Field (doubleIndex n),Link 4 n→ℍ)) :
    (∫x,G x.2*(sumInputScore u (mean x.2) (D x.2) x.1)^2 ∂jointLaw n u W)=
      ∫U,G U*(∑l : Link 4 n,rowFisher u (mean U l) (D U l)) ∂fineLaw n W := by
  let F : C(Field n×Field (doubleIndex n),ℝ):=
    ⟨fun x=>G x.2*(sumInputScore u (mean x.2) (D x.2) x.1)^2,by
      have h:= (continuous_sumInputScore (ι:=Link 4 n) u).comp
        (show Continuous (fun x : Field n×Field (doubleIndex n)=>((mean x.2,D x.2),x.1)) from by
          apply Continuous.prodMk _ continuous_fst
          exact ((WilsonGeneratedFisher.actualCenters n).continuous.comp continuous_snd).prodMk
            (D.continuous.comp continuous_snd))
      exact (G.continuous.comp continuous_snd).mul (h.pow 2)⟩
  let R : C(Field (doubleIndex n),ℝ):=
    ⟨fun U=>G U*(∑l : Link 4 n,rowFisher u (mean U l) (D U l)),by fun_prop⟩
  change (∫x,F x ∂jointLaw n u W)=∫U,R U ∂fineLaw n W
  rw [jointLaw,integral_normalizedLaw _ _ (WilsonKernelTransport.joint_pos volume (kernel n u) W hW),
    fineLaw,integral_normalizedLaw _ _ hW]
  unfold expectation
  rw [WilsonKernelTransport.partition_joint]
  congr 1
  have h:=WilsonGeneratedFisher.joint_integral volume u (WilsonGeneratedFisher.actualCenters n) W F
  change (∫x,WilsonGeneratedFisher.jointDensity u (WilsonGeneratedFisher.actualCenters n) W x*F x)=_
  apply h.trans
  apply integral_congr_ae
  exact ae_of_all _ (fun U=>by
    dsimp only [F,R,ContinuousMap.coe_mk,WilsonGeneratedFisher.actualCenters]
    simp_rw [←mul_assoc,mul_comm _ (G U),mul_assoc]
    rw [integral_const_mul,product_input_fisher]
    ring)

/-- The full next-kernel score has an O(beta) source-marked second moment,
with no selected-link cardinality multiplier from its cross terms. The
retained output is integrated, not fixed. -/
theorem source_joint_input_fisher {β s u : ℝ} (hβ : 1≤β) (hs : 4*β≤s)
    (hu : 0≤u) (huβ : u≤8*β) (n j : ℕ)
    (T : Finset (Plaquette 4 (doubleIndex n)))
    (D : C(Field (doubleIndex n),Link 4 n→ℍ)) (b : Link 4 n→ℝ)
    (hb : ∀l,0≤b l) (hD : ∀U l,‖D U l‖^2≤b l) :
    (∫x,Real.exp (sourceRate*β*energy j T x.2)*
        (sumInputScore u (mean x.2) (D x.2) x.1)^2
      ∂jointLaw n u (WilsonGeneratedSourceEntry.density n β s))≤
      inputFisherPrice*β*(∑l,b l)*Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ)) := by
  let G : C(Field (doubleIndex n),ℝ):=⟨fun U=>Real.exp (sourceRate*β*energy j T U),by fun_prop⟩
  change (∫x,G x.2*(sumInputScore u (mean x.2) (D x.2) x.1)^2
    ∂jointLaw n u (WilsonGeneratedSourceEntry.density n β s))≤_
  rw [joint_input_fisher_identity n u _ (WilsonGeneratedSourceEntry.density_pos n β s) G D]
  simp_rw [Finset.mul_sum]
  have hi (l : Link 4 n) : Integrable
      (fun U=>G U*rowFisher u (mean U l) (D U l))
      (fineLaw n (WilsonGeneratedSourceEntry.density n β s)) := by
    let : IsProbabilityMeasure (fineLaw n (WilsonGeneratedSourceEntry.density n β s)):=
      isProbabilityMeasure_normalizedLaw volume _ (WilsonGeneratedSourceEntry.density_pos n β s)
    exact ci _ (by fun_prop)
  rw [integral_finsetSum _ (fun l _=>hi l)]
  have hh:=sum_le_sum (s:=univ) (fun l _=>source_rowFisher hβ hs hu huβ (hb l) n j l T
    ⟨fun U=>D U l,(continuous_apply l).comp D.continuous⟩ (fun U=>hD U l))
  exact hh.trans_eq (by simp only [←Finset.sum_mul,←Finset.mul_sum])

open WilsonGeneratedFisher WilsonKernelOutputResponse

private lemma rotation_unitJet {ι : Type} (a : ι→Frame) (c : ι→ℝ)
    (U : ι→SU2) (e : ι) :
    UnitCurveJet (fun t=>quaternion (rotation a c t U e)) 0 |c e| := by
  have hd (t : ℝ):=WilsonKernelInputResponse.hasDerivAt_rotation a c U t e
  have he : deriv (fun t=>quaternion (rotation a c t U e))=
      fun t=>c e • (generator (a e)*quaternion (rotation a c t U e)) :=
    funext (fun t=>(hd t).deriv)
  constructor
  · simp only [rotation,quaternion_mul,quaternion_flow]
    fun_prop
  · exact fun _=>norm_quaternion _
  · exact abs_nonneg _
  · rw [(hd 0).deriv]
    simp [tangent,norm_smul,norm_mul,generator,norm_quaternion]
  · have ha : HasDerivAt (fun t=>c e • (generator (a e)*quaternion (rotation a c t U e)))
        (c e • (generator (a e)*tangent a c (rotation a c 0 U) e)) 0:=by
      convert! (((hd 0).const_mul (generator (a e))).const_smul (c e)) using 1
    rw [he,ha.deriv]
    simp only [tangent,norm_smul,Real.norm_eq_abs,norm_mul,generator,norm_quaternion,mul_one,one_mul]
    nlinarith only []

def rotationDirections (n : ℕ) (a : Link 4 (doubleIndex n)→Frame)
    (c : Link 4 (doubleIndex n)→ℝ) : C(Field (doubleIndex n),Link 4 n→ℍ) :=
  ⟨fun U l=>meanDifferential U (tangent a c U) l,
    continuous_pi (fun l=>by fun_prop)⟩

def rotationBudget (n : ℕ) (c : Link 4 (doubleIndex n)→ℝ) (l : Link 4 n) : ℝ:=
  (1/16:ℝ)*∑ε : SU2WilsonAveragedHessian.PathIndex,(pathBudget (fun e=>|c e|) l ε)^2

lemma rotationBudget_nonneg (n : ℕ) (c : Link 4 (doubleIndex n)→ℝ) (l : Link 4 n) :
    0≤rotationBudget n c l:=by unfold rotationBudget;positivity

lemma rotationBudget_mass (n : ℕ) (c : Link 4 (doubleIndex n)→ℝ) :
    (∑l,rotationBudget n c l)≤129*∑e,c e^2 := by
  have hh:=sum_pathBudget_sq_le (fun e : Link 4 (doubleIndex n)=>|c e|)
  simp only [MaxwellAveragedGap.mass,sq_abs] at hh
  unfold rotationBudget
  rw [←mul_sum]
  have hm:=sum_nonneg (s:=univ) (fun e _=>sq_nonneg (c e))
  nlinarith only [hh,hm]

lemma rotationDirections_bound (n : ℕ) (a : Link 4 (doubleIndex n)→Frame)
    (c : Link 4 (doubleIndex n)→ℝ) (U : Field (doubleIndex n)) (l : Link 4 n) :
    ‖rotationDirections n a c U l‖^2≤
      (1/16:ℝ)*∑ε : SU2WilsonAveragedHessian.PathIndex,
        (pathBudget (fun e=>|c e|) l ε)^2 := by
  let P:=fun (ε : SU2WilsonAveragedHessian.PathIndex) (t : ℝ)=>quaternion (path (rotation a c t U) l ε)
  have hp (ε : SU2WilsonAveragedHessian.PathIndex):=unitCurveJet_path (fun t=>rotation a c t U)
    (fun e=>|c e|) 0 (fun e=>rotation_unitJet a c U e) l ε
  have h:=(meanCurve_jet_bounds P (fun ε=>pathBudget (fun e=>|c e|) l ε) 0 hp).1
  have hd:=hasDerivAt_mean (fun t=>rotation a c t U) (tangent a c U) 0
    (fun e=>by simpa only [rotation_zero] using WilsonKernelInputResponse.hasDerivAt_rotation a c U 0 e) l
  have he : meanCurve P=fun t=>mean (rotation a c t U) l:=rfl
  rw [he,hd.deriv] at h
  simpa only [rotation_zero,rotationDirections,ContinuousMap.coe_mk] using h

/-- Actual original-link rotations, both implementing kernels and the
first generated prior remain explicit. The constant precedes volume,
source anchors and every collection of rotation frames. -/
theorem actual_input_fisher {β s u : ℝ} (hβ : 1≤β) (hs : 4*β≤s)
    (hu : 0≤u) (huβ : u≤8*β) (n j : ℕ)
    (T : Finset (Plaquette 4 (doubleIndex n)))
    (a : Link 4 (doubleIndex n)→Frame) (c : Link 4 (doubleIndex n)→ℝ) :
    (∫x,Real.exp (sourceRate*β*energy j T x.2)*(inputScore n u x.1 a c x.2)^2
      ∂jointLaw n u (WilsonGeneratedSourceEntry.density n β s))≤
      (129*inputFisherPrice)*β*(∑e,c e^2)*Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ)) := by
  have h:=source_joint_input_fisher hβ hs hu huβ n j T (rotationDirections n a c)
    (rotationBudget n c) (rotationBudget_nonneg n c) (fun U l=>rotationDirections_bound n a c U l)
  have hm:=mul_le_mul_of_nonneg_left (rotationBudget_mass n c)
    (show 0 ≤ inputFisherPrice*β*Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ)) by positivity [inputFisherPrice_pos])
  change (∫x,Real.exp (sourceRate*β*energy j T x.2)*
    (sumInputScore u (mean x.2) (rotationDirections n a c x.2) x.1)^2
      ∂jointLaw n u (WilsonGeneratedSourceEntry.density n β s))≤_
  exact h.trans (by convert hm using 1 <;> ring)

/-- Only the positive excess over the leading input precision is charged. -/
def rowExcess (s : ℝ) (q d : ℍ) : ℝ:=max 0 (rowFisher s q d-s*‖d‖^2)

@[fun_prop] lemma continuous_rowExcess (s : ℝ) :
    Continuous (fun p : ℍ×ℍ=>rowExcess s p.1 p.2) := by
  unfold rowExcess
  fun_prop

/-- The leading width is retained exactly; the curvature-dependent excess
vanishes in relative size after averaging under the source bound. -/
theorem rowExcess_curvature {s : ℝ} (hs : 0≤s) {n : ℕ}
    (U : Field (doubleIndex n)) (l : Link 4 n) (d : ℍ) :
    rowExcess s (mean U l) d≤
      (416+512*s*neighborhoodAction U l+(2:ℝ)^19*s^2*(neighborhoodAction U l)^2)*‖d‖^2 := by
  have hA:=neighborhoodAction_nonneg U l
  unfold rowExcess
  apply max_le (by positivity)
  by_cases hr : (1/2:ℝ)≤‖mean U l‖
  · let r:=‖mean U l‖
    have hr0 : 0<r:=by change 1/2≤r at hr;linarith only [hr]
    have hr1 : r≤1:=norm_mean_le U l
    have hdiv : s/r≤s+2*s*(1-r) := by
      apply (div_le_iff₀ hr0).mpr
      have hh:=mul_nonneg hs (mul_nonneg (show 0≤2*r-1 by change 1/2≤r at hr;linarith only [hr])
        (sub_nonneg.mpr hr1))
      nlinarith only [hh]
    have hc:=mul_le_mul_of_nonneg_left (normDefect_local U l) (mul_nonneg (by norm_num : (0:ℝ)≤2) hs)
    have hcoef : s/r+416≤s+416+512*s*neighborhoodAction U l:=by
      change 2*s*(1-r)≤2*s*(256*neighborhoodAction U l) at hc
      nlinarith only [hdiv,hc]
    have h:=(rowFisher_radial hs (mean U l) d hr).trans
      (mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖d‖))
    have hq : 0≤(2:ℝ)^19*s^2*(neighborhoodAction U l)^2*‖d‖^2:=by positivity
    nlinarith only [h,hq]
  · have hh:=WilsonKernelGlobalBudget.short_mean_witness U l (lt_of_not_ge hr)
    have hsq : (1:ℝ)≤262144*(neighborhoodAction U l)^2:=by nlinarith only [hh,hA]
    have hm:=mul_le_mul_of_nonneg_left hsq (mul_nonneg (sq_nonneg s) (sq_nonneg ‖d‖))
    have hg:=rowFisher_global s (mean U l) d
    have hz : 0≤s*‖d‖^2:=mul_nonneg hs (sq_nonneg _)
    have hp : 0≤(416+512*s*neighborhoodAction U l)*‖d‖^2:=by positivity
    nlinarith only [hm,hg,hz,hp]

def inputExcessPrice : ℝ:=2464+((2:ℝ)^25+2048)*curvatureMomentPrice

lemma inputExcessPrice_pos : 0 < inputExcessPrice := by
  unfold inputExcessPrice
  positivity [curvatureMomentPrice_pos]

/-- The positive Fisher excess has a source-marked constant independent
of beta and volume, under the actual full first generated law. -/
theorem source_rowExcess {β s u b : ℝ} (hβ : 1≤β) (hs : 4*β≤s)
    (hu : 0≤u) (huβ : u≤8*β) (hb : 0≤b)
    (n j : ℕ) (l : Link 4 n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (D : C(Field (doubleIndex n),ℍ)) (hD : ∀U,‖D U‖^2≤b) :
    (∫U,Real.exp (sourceRate*β*energy j T U)*rowExcess u (mean U l) (D U)
      ∂fineLaw n (WilsonGeneratedSourceEntry.density n β s))≤
      inputExcessPrice*b*Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ)) := by
  have hβ0 : 0<β:=by linarith only [hβ]
  have hu2:=pow_le_pow_left₀ hu huβ 2
  have hp (U : Field (doubleIndex n)) : rowExcess u (mean U l) (D U)≤
      b*(2464+((2:ℝ)^25+2048)*β^2*(neighborhoodAction U l)^2) := by
    let A:=neighborhoodAction U l
    have hA : 0≤A:=neighborhoodAction_nonneg U l
    have h:=rowExcess_curvature hu U l (D U)
    have hd:=mul_le_mul_of_nonneg_left (hD U)
      (show 0≤416+512*u*A+(2:ℝ)^19*u^2*A^2 by positivity)
    have hlin:=mul_le_mul_of_nonneg_right huβ hA
    have hquad:=mul_le_mul_of_nonneg_right hu2 (sq_nonneg A)
    have hc : 416+512*u*A+(2:ℝ)^19*u^2*A^2≤
        2464+((2:ℝ)^25+2048)*β^2*A^2 := by
      nlinarith only [hlin,hquad,sq_nonneg (β*A-1)]
    exact (h.trans hd).trans (by convert mul_le_mul_of_nonneg_right hc hb using 1; ring)
  exact source_curvature_envelope hβ0 hs (by norm_num : (0:ℝ)≤2464)
    (by norm_num : (0:ℝ)≤2^25+2048) hb n j l T
    ⟨fun U=>rowExcess u (mean U l) (D U),by fun_prop⟩ hp

/-- The leading input precision is kept inside its actual fine-law
expectation. Only a beta-independent excess is charged. -/
theorem source_joint_input_fisher_sharp {β s u : ℝ} (hβ : 1≤β) (hs : 4*β≤s)
    (hu : 0≤u) (huβ : u≤8*β) (n j : ℕ)
    (T : Finset (Plaquette 4 (doubleIndex n)))
    (D : C(Field (doubleIndex n),Link 4 n→ℍ)) (b : Link 4 n→ℝ)
    (hb : ∀l,0≤b l) (hD : ∀U l,‖D U l‖^2≤b l) :
    (∫x,Real.exp (sourceRate*β*energy j T x.2)*
        (sumInputScore u (mean x.2) (D x.2) x.1)^2
      ∂jointLaw n u (WilsonGeneratedSourceEntry.density n β s))≤
      u*(∫U,Real.exp (sourceRate*β*energy j T U)*(∑l,‖D U l‖^2)
        ∂fineLaw n (WilsonGeneratedSourceEntry.density n β s))+
      inputExcessPrice*(∑l,b l)*Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ)) := by
  let μ:=fineLaw n (WilsonGeneratedSourceEntry.density n β s)
  let : IsProbabilityMeasure μ:=isProbabilityMeasure_normalizedLaw volume _
    (WilsonGeneratedSourceEntry.density_pos n β s)
  let G : C(Field (doubleIndex n),ℝ):=⟨fun U=>Real.exp (sourceRate*β*energy j T U),by fun_prop⟩
  change (∫x,G x.2*(sumInputScore u (mean x.2) (D x.2) x.1)^2
    ∂jointLaw n u (WilsonGeneratedSourceEntry.density n β s))≤_
  rw [joint_input_fisher_identity n u _ (WilsonGeneratedSourceEntry.density_pos n β s) G D]
  have hp (U : Field (doubleIndex n)) : G U*(∑l,rowFisher u (mean U l) (D U l))≤
      u*(G U*∑l,‖D U l‖^2)+∑l,G U*rowExcess u (mean U l) (D U l) := by
    have hh:=sum_le_sum (s:=univ) (fun l _=>
      le_max_right 0 (rowFisher u (mean U l) (D U l)-u*‖D U l‖^2))
    change (∑l,(rowFisher u (mean U l) (D U l)-u*‖D U l‖^2))≤
      ∑l,rowExcess u (mean U l) (D U l) at hh
    have hm:=mul_le_mul_of_nonneg_left hh (show 0≤G U from (Real.exp_pos _).le)
    simp only [Finset.sum_sub_distrib,←Finset.mul_sum] at hm ⊢
    nlinarith only [hm]
  have hF : Integrable (fun U=>G U*(∑l,rowFisher u (mean U l) (D U l))) μ :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (by fun_prop)
  have hB : Integrable (fun U=>G U*(∑l,‖D U l‖^2)) μ:=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (by fun_prop)
  have hE (l : Link 4 n) : Integrable (fun U=>G U*rowExcess u (mean U l) (D U l)) μ:=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (by fun_prop)
  have hi:=integral_mono hF ((hB.const_mul u).add (integrable_finsetSum _ (fun l _=>hE l))) hp
  simp only [Pi.add_apply] at hi
  rw [integral_add (hB.const_mul _) (integrable_finsetSum _ (fun l _=>hE l)),
    integral_const_mul,integral_finsetSum _ (fun l _=>hE l)] at hi
  have he:=sum_le_sum (s:=univ) (fun l _=>source_rowExcess hβ hs hu huβ (hb l) n j l T
    ⟨fun U=>D U l,(continuous_apply l).comp D.continuous⟩ (fun U=>hD U l))
  have he' : (∑l,∫U,G U*rowExcess u (mean U l) (D U l) ∂μ)≤
      inputExcessPrice*(∑l,b l)*Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ)):=by
    simpa only [G,μ,ContinuousMap.coe_mk,←Finset.sum_mul,←Finset.mul_sum] using! he
  exact hi.trans (add_le_add (le_refl _) he')

/-- The actual link-rotation score has its leading conditional-kernel
precision plus a volume-independent, beta-independent excess. This is
averaged over the full next retained law, not a pointwise conditional reserve. -/
theorem actual_input_fisher_sharp {β s u : ℝ} (hβ : 1≤β) (hs : 4*β≤s)
    (hu : 0≤u) (huβ : u≤8*β) (n j : ℕ)
    (T : Finset (Plaquette 4 (doubleIndex n)))
    (a : Link 4 (doubleIndex n)→Frame) (c : Link 4 (doubleIndex n)→ℝ) :
    (∫x,Real.exp (sourceRate*β*energy j T x.2)*(inputScore n u x.1 a c x.2)^2
      ∂jointLaw n u (WilsonGeneratedSourceEntry.density n β s))≤
      u*(∫U,Real.exp (sourceRate*β*energy j T U)*(∑l,‖rotationDirections n a c U l‖^2)
        ∂fineLaw n (WilsonGeneratedSourceEntry.density n β s))+
      (129*inputExcessPrice)*(∑e,c e^2)*Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ)) := by
  have h:=source_joint_input_fisher_sharp hβ hs hu huβ n j T (rotationDirections n a c)
    (rotationBudget n c) (rotationBudget_nonneg n c) (fun U l=>rotationDirections_bound n a c U l)
  have hm:=mul_le_mul_of_nonneg_left (rotationBudget_mass n c)
    (show 0 ≤ inputExcessPrice*Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ)) by positivity [inputExcessPrice_pos])
  have he : inputExcessPrice*(∑l,rotationBudget n c l)*Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ))≤
      (129*inputExcessPrice)*(∑e,c e^2)*Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ)) := by
    nlinarith only [hm]
  exact h.trans (add_le_add (le_refl _) he)

/-- An explicit threshold for the averaged input variance error, chosen
before torus volume and all link-rotation frames. -/
def inputExcessThreshold (ε : ℝ) : ℝ:=max 1 (129*inputExcessPrice/ε)

/-- At the unchanged width in both steps, the next kernel's input Fisher
excess is arbitrarily small relative to beta after averaging the output.
The leading term uses the actual nonlinear mean derivatives. -/
theorem fixed_width_input_excess_small {βStart β ε : ℝ} (hε : 0<ε)
    (hβ : inputExcessThreshold ε≤β) (hStart : β≤βStart) (n : ℕ)
    (a : Link 4 (doubleIndex n)→Frame) (c : Link 4 (doubleIndex n)→ℝ) :
    (∫x,(inputScore n (4*βStart) x.1 a c x.2)^2
      ∂jointLaw n (4*βStart) (WilsonGeneratedSourceEntry.density n βStart (4*βStart)))≤
      (4*βStart)*(∫U,(∑l,‖rotationDirections n a c U l‖^2)
        ∂fineLaw n (WilsonGeneratedSourceEntry.density n βStart (4*βStart)))+
      (ε*β)*(∑e,c e^2) := by
  have hβ1 : 1≤β:=(le_max_left _ _).trans hβ
  have hsmall : 129*inputExcessPrice≤ε*β:=by
    have h:= (le_max_right 1 (129*inputExcessPrice/ε)).trans hβ
    have hh:=(div_le_iff₀ hε).mp h
    nlinarith only [hh]
  have hStart1 : 1≤βStart:=hβ1.trans hStart
  have h:=actual_input_fisher_sharp hStart1 (le_refl (4*βStart))
    (show 0≤4*βStart by linarith only [hStart1])
    (show 4*βStart≤8*βStart by linarith only [hStart1]) n 0 ∅ a c
  simp only [energy,Finset.sum_empty,Finset.card_empty,Nat.cast_zero,
    mul_zero,Real.exp_zero,one_mul,mul_one] at h
  exact h.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hsmall
    (sum_nonneg (fun _ _=>sq_nonneg _))))

end Mettapedia.QuantumTheory.YangMills.WilsonGeneratedInputFisher
