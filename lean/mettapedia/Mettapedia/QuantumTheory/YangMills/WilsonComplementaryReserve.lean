/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonIntegerComplement
import Mettapedia.QuantumTheory.YangMills.WilsonCurvedReserve

/-!
# Conditional Wilson reserve from complementary kinetic factors

The full integer reference is at most 1025 times physical curl energy on
`WilsonIntegerComplement.curvatureWindow`. Combining this upper bound with
the existing averaged-curl lower comparison gives the explicit ratio
`q = 1 / (4460594 * 1025)` for the actual covariant row minimum.

Set `lambda = q * kineticRate 4 / 2` and restrict curvature to the minimum
of the complementary window and the previous curved reserve window.
`normalized_curved_chart_reserve` proves a Hessian lower bound
`lambda * beta / 2` for the exact next normalized chart density, after
paying its signed contacts, first-integral score variance, kernel
normalization and logarithmic Haar Jacobian. The thermal threshold and all
constants precede volume and retained fields. The underlying prior remains
the specified completed first regular integral, with its Chart hypotheses.

No flat-holonomy restriction or minimum torus side is added. The smaller
curvature window is essential. This improvement does not pay source means,
normalized bad-region interfaces, full-Haar reconstruction or arbitrary
integration histories.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Finset MeasureTheory Set Filter
open scoped Classical Quaternion InnerProductSpace Topology
namespace Mettapedia.QuantumTheory.YangMills.WilsonComplementaryReserve
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonCoordinates
open SU2WilsonAveragedBlock SU2WilsonAveragedPaths SU2WilsonAveragedRooted
open WilsonFlatKineticComparison WilsonFlatKineticElimination
open WilsonKineticResponse hiding Tangent
open WilsonReferenceTangentLift WilsonCovariantCommutator

def curvatureRatio : ℝ := 1/(4460594*1025)
lemma curvatureRatio_pos : 0<curvatureRatio := by norm_num [curvatureRatio]
lemma curvatureRatio_le_one : curvatureRatio≤1 := by norm_num [curvatureRatio]

def curvatureWindow : ℝ := min WilsonCurvedReserve.curvatureWindow WilsonIntegerComplement.curvatureWindow
lemma curvatureWindow_pos : 0<curvatureWindow :=
  lt_min WilsonCurvedReserve.curvatureWindow_pos WilsonIntegerComplement.curvatureWindow_pos

lemma row_curvature_lower (n : ℕ) (V : Field n) (θ : ℝ) (hθ : 0≤θ)
    (hreg : Regular V θ) (hsmall : θ≤curvatureWindow)
    (B : Link 4 n→Vector) (X : Tangent n) :
    curvatureRatio*fieldEnergy V (fun e=>imaginary (B e))≤‖rowL n 0 4 V (B,X)‖^2 := by
  have h:=WilsonAveragedCurl.physical_curvature_lower 0 V θ hθ hreg
    ((hsmall.trans (min_le_left _ _)).trans (min_le_left _ _)) B X
  have hu:=WilsonIntegerComplement.integerQuadratic_le_1025 (referenceLift V) θ hθ
    (WilsonReferenceGram.referenceLift_regular V θ hθ hreg)
    (hsmall.trans (min_le_right _ _)) 0 (fun e=>vectorL (rootJet n X e))
  rw [imaginary_rootJet] at hu
  have hm : (∑e : Link 4 n,‖rootBlockL n V X e-imaginary (B e)‖^2)=
      countingMass ((fun e=>imaginary (B e))-rootBlockL n V X) := by
    unfold countingMass
    apply sum_congr rfl
    intro e _
    rw [norm_sub_rev]
    rfl
  rw [hm] at h
  have he:=fieldEnergy_nonneg (referenceLift V) (rootJet n X)
  have hm0:=countingMass_nonneg ((fun e=>imaginary (B e))-rootBlockL n V X)
  have hcost : fieldEnergy V (fun e=>imaginary (B e))≤
      (4460594*1025)*(fieldEnergy (referenceLift V) (rootJet n X)+
        4*countingMass ((fun e=>imaginary (B e))-rootBlockL n V X)) := by
    nlinarith only [h,hu,he,hm0]
  rw [WilsonCurvedKinetic.row_zero_norm_sq n (by norm_num : (0:ℝ)≤4)]
  unfold curvatureRatio
  rw [one_div_mul_eq_div]
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<4460594*1025)).mpr (by nlinarith only [hcost])

lemma generated_curvature_lower (n : ℕ) (V : Field n) (θ : ℝ) (hθ : 0≤θ)
    (hreg : Regular V θ) (hsmall : θ≤curvatureWindow)
    (B : Link 4 n→Vector) :
    curvatureRatio*fieldEnergy V (fun e=>imaginary (B e))≤2*generatedQuadratic n 0 4 V B := by
  have h:=Mettapedia.Analysis.HilbertQuadraticElimination.lower_eliminated
    (noiseRows n 0 4 V) (retainedRows n 0 4 V B)
    (c:=curvatureRatio*fieldEnergy V (fun e=>imaginary (B e)))
    (fun X=>by simpa only [←rowL_split] using row_curvature_lower n V θ hθ hreg hsmall B X)
  unfold generatedQuadratic
  linarith only [h]

open WilsonHaarSchurResponse (classicalRay coarseRay)
open WilsonConditionalKinetic (kineticRate kineticRate_pos)
open WilsonFlatGaussianSources (rootVectorL)

def conditionalRate : ℝ := curvatureRatio*kineticRate 4/2
lemma conditionalRate_pos : 0<conditionalRate := by
  unfold conditionalRate
  positivity [curvatureRatio_pos,kineticRate_pos (by norm_num : (0:ℝ)<4)]

lemma generated_conditional_gap (n : ℕ) (V : Field n) (θ : ℝ) (hθ : 0≤θ)
    (hreg : Regular V θ) (hsmall : θ≤curvatureWindow)
    {δ : ℝ} (hδ : 4≤δ) (A : Tangent n) :
    conditionalRate*SU2HaarLaplace.coordinateMass A≤
      2*generatedQuadratic (doubleIndex n) 0 4 (referenceLift V) (rootVectorL n A)+
        δ*countingMass (rootBlockL n V A) := by
  have hgs:=generated_curvature_lower (doubleIndex n) (referenceLift V) θ hθ
    (WilsonReferenceGram.referenceLift_regular V θ hθ hreg) hsmall
    (rootVectorL n A)
  change curvatureRatio*fieldEnergy (referenceLift V) (fun e=>imaginary (vectorL (rootJet n A e)))≤_ at hgs
  rw [imaginary_rootJet] at hgs
  have hg:=WilsonCurvedReserve.root_curved_gap n V θ hθ hreg A
  have hθb : θ≤kineticRate 4/1056:=(hsmall.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hm : 0≤SU2HaarLaplace.coordinateMass A:=sum_nonneg (fun _ _=>sq_nonneg _)
  have hgap : kineticRate 4/2*SU2HaarLaplace.coordinateMass A≤
      fieldEnergy (referenceLift V) (rootJet n A)+4*countingMass (rootBlockL n V A) := by
    nlinarith [mul_le_mul_of_nonneg_right hθb hm]
  have hp:=mul_le_mul_of_nonneg_left hgap curvatureRatio_pos.le
  have hb:=countingMass_nonneg (rootBlockL n V A)
  have hq:=curvatureRatio_le_one
  unfold conditionalRate
  nlinarith only [hp,hgs,mul_le_mul_of_nonneg_right hq hb,mul_le_mul_of_nonneg_right hδ hb]

open WilsonCurrentChart WilsonRegularCovariance
open WilsonRegularCurrent (chartDensity normalizer)
open WilsonConditionalCenter (centerGap centerGap_pos)

open WilsonCurvedReserve (chartDebit chartDebit_pos)

def thermalThreshold (p : ℝ) : ℝ :=
  max (chartThreshold p (conditionalRate/4))
    (max ((p/curvatureWindow)^2) ((4*chartDebit*p/conditionalRate)^2))

lemma thermalThreshold_pos (p : ℝ) : 0<thermalThreshold p :=
  (chartThreshold_positive _ _).trans_le (le_max_left _ _)

private lemma thermal_ratio_bound {p β c : ℝ} (hβ : 0<β) (hc : 0<c)
    (h : (p/c)^2≤β) : p/Real.sqrt β≤c := by
  have hs:=Real.sqrt_pos.mpr hβ
  have hr : p/c≤Real.sqrt β := by
    nlinarith only [h,Real.sq_sqrt hβ.le,hs.le]
  have ht:=(div_le_iff₀ hc).mp hr
  exact (div_le_iff₀ hs).mpr (by nlinarith only [ht])

theorem normalized_curved_chart_reserve {p : ℝ} (hp : 0≤p)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {δ : ℝ} (hδ4 : 4≤δ) (hδ8 : δ≤8)
    (V : Field n) (hbase : hn ▸ R.retained=referenceLift V)
    (hparam : R.p≤p) (hreg : Regular V (p/Real.sqrt R.β))
    (hβ : thermalThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hb : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (B A : Tangent n) (hB : ∀i,‖B i‖≤p/Real.sqrt R.β) :
    (conditionalRate/2*R.β)*SU2HaarLaplace.coordinateMass A≤
      deriv (deriv (fun t : ℝ=>-Real.log
        (chartDensity R hn (δ*R.β) V (B+t • A)/normalizer R hn (δ*R.β) V))) 0 := by
  have hβ0 : 0<R.β := by linarith [R.coupling]
  have hs:=Real.sqrt_pos.mpr hβ0
  have hc : chartThreshold p (conditionalRate/4)≤R.β := (le_max_left _ _).trans hβ
  have hwin : (p/curvatureWindow)^2≤R.β :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hsmall:=thermal_ratio_bound hβ0 curvatureWindow_pos hwin
  have hrat : (4*chartDebit*p/conditionalRate)^2≤R.β :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  have hdebit : chartDebit*(p/Real.sqrt R.β)≤conditionalRate/4 := by
    have hbound : (p/(conditionalRate/(4*chartDebit)))^2≤R.β := by
      convert hrat using 1
      field_simp
    have hr:=thermal_ratio_bound hβ0 (by positivity [conditionalRate_pos,chartDebit_pos]) hbound
    have hh:=mul_le_mul_of_nonneg_left hr chartDebit_pos.le
    have he : chartDebit*(conditionalRate/(4*chartDebit))=conditionalRate/4 := by
      field_simp [chartDebit_pos.ne']
    rwa [he] at hh
  have hcurv : WilsonRegularCurved.curvatureDebit (R.p/Real.sqrt R.β)+32*(p/Real.sqrt R.β)≤
      conditionalRate/4 := by
    have hrp:=div_le_div_of_nonneg_right hparam hs.le
    have hx:=mul_le_mul_of_nonneg_left hrp
      (show 0≤19968/centerGap^2 by positivity)
    unfold WilsonRegularCurved.curvatureDebit
    have he : 19968*(R.p/Real.sqrt R.β)/centerGap^2=(19968/centerGap^2)*(R.p/Real.sqrt R.β) := by ring
    rw [he]
    unfold chartDebit at hdebit
    nlinarith only [hx,hdebit]
  have hl:=normalized_covariant_chart_lower hp (by positivity [conditionalRate_pos])
    R hn hδ4 hδ8 V hbase hc hcutoff hradius hb B A hB
  have hg:=mul_le_mul_of_nonneg_left
    (generated_conditional_gap n V (p/Real.sqrt R.β) (by positivity) hreg hsmall hδ4 A) hβ0.le
  have hM : 0≤SU2HaarLaplace.coordinateMass A:=sum_nonneg (fun _ _=>sq_nonneg _)
  have hd:=mul_le_mul_of_nonneg_right hcurv (mul_nonneg hβ0.le hM)
  nlinarith only [hl,hg,hd]

end Mettapedia.QuantumTheory.YangMills.WilsonComplementaryReserve
