/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentChart
import Mettapedia.QuantumTheory.YangMills.WilsonReferenceCurvature

/-!
# A curved conditional reserve for the next regular Wilson integration

The positive integer reference bounds every trial cost from below by coarse
curvature energy. Its curvature upper bound compares that reference trial
cost with the actual one-step covariant row cost. Taking the actual row
minimum therefore proves `generated_curvature_lower`, without identifying
the reference and generated quadratic forms at curved fields.

Put C = max(1, curvatureUpper), q = 1/(4460594*C), k = kineticRate(4),
w = min(WilsonAveragedCurl.curvatureWindow, k/1056), and lambda = q*k/2.
These constants are positive and precede volume and retained backgrounds.
At curvature at most w, the actual covariant row minimum plus the next
block penalty has gap lambda. The root comparison retains the signed
Wilson contact: its debit is 528*theta times tangent mass.

For p>=0, let D = 19968/centerGap^2+32 and

  thermalThreshold(p) = max(chartThreshold(p,lambda/4),
                            (p/w)^2, (4*D*p/lambda)^2).

`normalized_curved_chart_reserve` proves, throughout the next logarithmic
chart, D2[-log(chartDensity/normalizer)](B)[A,A] >= lambda*beta*mass(A)/2.
The same completed regular first prior, next normalized kernel, full
free-root Haar normalizer and logarithmic Jacobian are retained. The next
penalty delta lies in [4,8]. All inherited Chart hypotheses remain; its
thermal parameter must be <=p. The retained curvature, cutoff, twice the
first radius, exterior and next logarithms obey the stated p/sqrt(beta)
bounds, and beta>=thermalThreshold(p). The primitive first-integral
agreement retains its separate half-cutoff hypotheses.

This proves a small-curvature reserve for one fixed regular-generated
prior, including flat holonomies. Tree variables remain fixed. It is not
gauge assembly, a full-Haar reconstruction, an arbitrary-depth inductive
contract, or local kinetic domination of nonlinear sourced interactions.
Fresh normalized local partition ratios, source-dependent minima, retained
winding terms and connected bad interfaces remain separate obligations.
No additive coupling evolution follows from this conditional gap.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Finset MeasureTheory Set Filter
open scoped Classical Quaternion InnerProductSpace Topology
namespace Mettapedia.QuantumTheory.YangMills.WilsonCurvedReserve
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonCoordinates
open SU2WilsonAveragedBlock SU2WilsonAveragedPaths SU2WilsonAveragedRooted
open WilsonFlatKineticComparison WilsonFlatKineticElimination
open WilsonKineticResponse hiding Tangent
open WilsonReferenceTangentLift WilsonCovariantCommutator

def comparisonConstant : ℝ := max 1 curvatureUpper
lemma comparisonConstant_pos : 0<comparisonConstant := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
def curvatureRatio : ℝ := 1/(4460594*comparisonConstant)
lemma curvatureRatio_pos : 0<curvatureRatio := by unfold curvatureRatio; positivity [comparisonConstant_pos]
lemma curvatureRatio_le_one : curvatureRatio≤1 := by
  have h : (1:ℝ)≤comparisonConstant:=le_max_left _ _
  unfold curvatureRatio
  apply (div_le_iff₀ (by positivity [comparisonConstant_pos])).mpr
  nlinarith

lemma row_curvature_lower (n : ℕ) (V : Field n) (θ : ℝ) (hθ : 0≤θ)
    (hreg : Regular V θ) (hsmall : θ≤WilsonAveragedCurl.curvatureWindow)
    (B : Link 4 n→Vector) (X : Tangent n) :
    curvatureRatio*fieldEnergy V (fun e=>imaginary (B e))≤‖rowL n 0 4 V (B,X)‖^2 := by
  have h:=WilsonAveragedCurl.physical_curvature_lower 0 V θ hθ hreg hsmall B X
  have hu:=integerQuadratic_upper_curvature (referenceLift V) 0 (fun e=>vectorL (rootJet n X e))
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
  have hc : curvatureUpper≤comparisonConstant:=le_max_right _ _
  have h1 : (1:ℝ)≤comparisonConstant:=le_max_left _ _
  have hm0:=countingMass_nonneg ((fun e=>imaginary (B e))-rootBlockL n V X)
  have hcost : fieldEnergy V (fun e=>imaginary (B e))≤
      (4460594*comparisonConstant)*(fieldEnergy (referenceLift V) (rootJet n X)+
        4*countingMass ((fun e=>imaginary (B e))-rootBlockL n V X)) := by
    nlinarith [mul_le_mul_of_nonneg_right hc he,mul_le_mul_of_nonneg_right h1 hm0]
  rw [WilsonCurvedKinetic.row_zero_norm_sq n (by norm_num : (0:ℝ)≤4)]
  unfold curvatureRatio
  rw [one_div_mul_eq_div]
  exact (div_le_iff₀ (by positivity [comparisonConstant_pos])).mpr (by nlinarith only [hcost])

lemma generated_curvature_lower (n : ℕ) (V : Field n) (θ : ℝ) (hθ : 0≤θ)
    (hreg : Regular V θ) (hsmall : θ≤WilsonAveragedCurl.curvatureWindow)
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

lemma regular_plaquette_bound {n : ℕ} (V : Field n) (θ : ℝ) (hreg : Regular V θ) :
    ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ := by
  intro p
  rw [←SU2WilsonAveragedDissipation.faceAlong_eq_holonomy]
  exact hreg p.1 p.2.1.1 p.2.1.2

lemma root_curved_gap (n : ℕ) (V : Field n) (θ : ℝ) (hθ : 0≤θ)
    (hreg : Regular V θ) (A : Tangent n) :
    (kineticRate 4-528*θ)*SU2HaarLaplace.coordinateMass A≤
      fieldEnergy (referenceLift V) (rootJet n A)+4*countingMass (rootBlockL n V A) := by
  have hV:=regular_plaquette_bound V θ hreg
  have hj:=WilsonRegularCurved.classicalJoint_second n 4 V 0 A
  have he : classicalRay n 0 4 V 0 A=(fun t : ℝ=>chartClassicalAction n 4 V (t • A)) := by
    funext t
    change SU2WilsonAveragedClassical.classicalAction 4 (coarseRay n V 0 t) (rootedChart n V (t • A))=_
    have hv : coarseRay n V 0 t=V := by
      unfold coarseRay
      have hz : (fun e : Link 4 n=>imaginary ((0 : Link 4 n→Vector) e))=0 := by
        funext e
        simp
      rw [hz]
      exact leftVariation_zero_tangent V t
    rw [hv]
    rfl
  rw [he] at hj
  simp only [countingMass,Pi.sub_apply,Pi.zero_apply,map_zero,zero_sub,norm_neg] at hj
  have hl:=WilsonConditionalKinetic.classicalAction_second_lower (by norm_num : (0:ℝ)<4) n V A hθ hV
  have hc:=(abs_le.mp (WilsonCurvedHistoryHessian.rooted_contact_bound n V A hθ hV)).2
  have hk:=(abs_le.mp (WilsonCurvedKinetic.rooted_curvatureJet_sub_fieldEnergy_bound n V A hθ hV)).2
  unfold countingMass
  nlinarith only [hl,hj,hc,hk]

def curvatureWindow : ℝ := min WilsonAveragedCurl.curvatureWindow (kineticRate 4/1056)
lemma curvatureWindow_pos : 0<curvatureWindow :=
  lt_min WilsonAveragedCurl.curvatureWindow_pos (div_pos (kineticRate_pos (by norm_num)) (by norm_num))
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
    (WilsonReferenceGram.referenceLift_regular V θ hθ hreg) (hsmall.trans (min_le_left _ _))
    (rootVectorL n A)
  change curvatureRatio*fieldEnergy (referenceLift V) (fun e=>imaginary (vectorL (rootJet n A e)))≤_ at hgs
  rw [imaginary_rootJet] at hgs
  have hg:=root_curved_gap n V θ hθ hreg A
  have hθb : θ≤kineticRate 4/1056:=hsmall.trans (min_le_right _ _)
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

def chartDebit : ℝ := 19968/centerGap^2+32
lemma chartDebit_pos : 0<chartDebit := by unfold chartDebit; positivity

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

end Mettapedia.QuantumTheory.YangMills.WilsonCurvedReserve
