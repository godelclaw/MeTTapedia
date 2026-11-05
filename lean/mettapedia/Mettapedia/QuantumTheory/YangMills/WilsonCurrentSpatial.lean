/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonOutputSpatial
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentForces
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentMinima
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalReferenceLocality
import Mettapedia.ProbabilityTheory.ExponentialHessianLocalization

/-!
# Spatial control of the actual next Wilson conditional

The generated prior is composed with the exact root insertion. The
normalized averaged kernel and logarithmic Haar Jacobian are retained
as the existing local chart correction. Let g=`centerGap`, eta be the
positive posterior spatial rate, u its update rate, and lambda the
curved conditional rate. Define before all volume and field data

  P = 24 + (9216/g)*exp(u/2),
  E = P + 2*(sharpHessianUpper+9648)*exp(8*eta),
  K = 49*E*exponentialVolumeBound(4,eta),
  rho = min(eta/2, eta*lambda/(4*K)) > 0.

The actual current Hessian entries are bounded by
beta*E*exp(-2*eta*distance)*norm(a)*norm(b), and their eta-weighted
row is at most beta*K. Distances use the existing root origins.
The local kernel/Haar contacts, including the diagonal, are included.

The curved reserve then gives weighted coercivity beta*lambda/4.
For a constrained minimum b on the product ball of radius r,

  norm(b_i) <= C*r1,
  C = (192/lambda)*sqrt(49*exponentialVolumeBound(4,2*rho)),

where the first input radius and exterior are bounded by r1<=1.
The proof uses inward coordinatewise variations, not stationarity.
The source at this minimum costs at most
(1/2)*(p/sqrt(beta)+4*C*r1)^2*card(T). On the existing fresh source
interval, the complete minimum drop costs at most 403/402 times its
linear source value. The fluctuation partition ratio is still separate.

All inherited Chart, reference-lift and curved-reserve hypotheses
remain explicit. The second chart radius satisfies
0<=r<=min(p/sqrt(beta),g/2304); the thermal threshold implies r<=1/66.
The row theorem alone needs the latter two smallness bounds, 2*R.r<=1
and exterior norm<=1, without the curved-reserve assumptions.

These constants prove neither contraction nor repeated chart containment.
Interior containment additionally requires C*r1<r. When this inequality
fails, the radius bound itself may be stronger than the minimum estimate.
No per-level enlargement by C is justified. Centered physical-source
means, source-shifted fluctuation partition ratios and normalized
full-Haar regular/bad interfaces remain further obligations.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Finset Set
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonCurrentSpatial
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonAveragedBlock
open SU2WilsonAveragedRooted SU2WilsonAveragedSmallFieldHessian WilsonDyadicGeometry
open WilsonRegularCovariance WilsonRegularOutput WilsonRegularCurrent WilsonCurrentChart
open WilsonCurrentForces WilsonFlatGaussianSources WilsonLogChartContact
open SU2WilsonAveragedHaarFrames SU2WilsonAveragedFourier SU2WilsonAveragedAlias
open SU2WilsonAveragedCartanJets SU2WilsonAveragedConditionalLocality
open WilsonConditionalReferenceLocality WilsonConditionalOperatorBounds
open WilsonConditionalCenter (centerGap centerGap_pos chartCorrection)
open Mettapedia.ProbabilityTheory LogConcave LocalConvexity

lemma rootVectorL_eq_extendFree (n : ℕ) (A : Tangent n) :
    rootVectorL n A=extendFree n A := by
  funext e
  change vectorL (extendFree n (fun i=>imaginary (A i)) e)=extendFree n A e
  rw [←extendFree_map n vectorL (map_zero _)]
  simp only [vectorL_imaginary]

lemma rootVectorL_single (n : ℕ) (i : RootIndex n) (a : Vector) :
    rootVectorL n (Pi.single i a)=Pi.single (freeEdge n i) a := by
  rw [rootVectorL_eq_extendFree]
  funext e
  by_cases he : WilsonBlockGauge.IsTree e
  · rw [extendFree_tree n _ e he,Pi.single_eq_of_ne]
    intro hi
    exact freeEdge_not_tree n i (hi ▸ he)
  · obtain ⟨k,rfl⟩:=freeEdge_surjective n e he
    rw [extendFree_freeEdge]
    simp only [Pi.single_apply,(freeEdge_injective n).eq_iff]

def rootLink (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) (i : RootIndex n) :
    Link 4 R.n := hn.symm ▸ freeEdge n i

private lemma cast_single {n m : ℕ} (h : n=m) (i : Link 4 n) (a : Vector) :
    h ▸ (Pi.single i a : Link 4 n→Vector)=Pi.single (h ▸ i) a := by
  subst m
  rfl

private lemma cast_dist {n m : ℕ} (h : n=m) (i k : Link 4 n) :
    dist (h ▸ i) (h ▸ k)=dist i k := by
  subst m
  rfl

lemma rootChartL_single (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    (i : RootIndex n) (a : Vector) :
    rootChartL R hn (Pi.single i a)=Pi.single (rootLink R hn i) a := by
  rw [rootChartL_apply,rootVectorL_single,cast_single]
  rfl

lemma rootLink_dist_le (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) (i k : RootIndex n) :
    dist (rootOrigin n i) (rootOrigin n k)≤dist (rootLink R hn i) (rootLink R hn k) := by
  rw [rootLink,rootLink,cast_dist]
  exact rootOrigin_dist_le n i k

lemma prior_hessian_entry (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    (V : Field n) (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (B : Tangent n) (i k : RootIndex n) (a b : Vector) :
    fderiv ℝ (fderiv ℝ (fun X=>-Real.log (prior R hn (rootedChart n V X)))) B
      (Pi.single i a) (Pi.single k b)=
      WilsonOutputSpatial.entry R (rootChartL R hn B) (rootLink R hn i) (rootLink R hn k) a b := by
  have he : (fun X=>-Real.log (prior R hn (rootedChart n V X)))=
      fun X=>WilsonOutputSpatial.potential R (rootChartL R hn X) := by
    funext X
    rw [prior_chart R hn V hbase]
    rfl
  have hc : ContDiff ℝ 2 (WilsonOutputSpatial.potential R):=logOutput_smooth R R.retained
  rw [he,hessian_comp_linear_apply _ hc,rootChartL_single,rootChartL_single]
  rfl

lemma kernelHaar_eq_chartCorrection (n : ℕ) (β α : ℝ) (V : Field n) :
    kernelHaar n (α*β) V=chartCorrection n β α V := by
  funext X
  rw [WilsonConditionalCenter.chartCorrection_eq]
  simp only [kernelHaar,SU2WilsonAveragedNormalizer.relativeKernelCost_eq,
    sum_add_distrib,←mul_sum]
  rw [mul_comm β α]
  rfl

lemma hamiltonian_hessian_split (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    (α : ℝ) (V : Field n) (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (B A C : Tangent n) {r : ℝ} (hr : 0≤r) (hrsmall : r≤1/66) (hB : ∀i,‖B i‖≤r) :
    fderiv ℝ (fderiv ℝ (hamiltonian R hn (α*R.β) V)) B A C=
      fderiv ℝ (fderiv ℝ (fun X=>-Real.log (prior R hn (rootedChart n V X)))) B A C+
      fderiv ℝ (fderiv ℝ (chartCorrection n R.β α V)) B A C := by
  have he : hamiltonian R hn (α*R.β) V=
      (fun X=>-Real.log (prior R hn (rootedChart n V X)))+chartCorrection n R.β α V := by
    rw [←kernelHaar_eq_chartCorrection]
    funext X
    simp only [hamiltonian,kernelHaar,Pi.add_apply]
  rw [he]
  have hh:=iteratedFDeriv_add_apply (prior_chart_smooth R hn V hbase).contDiffAt
    (chartCorrection_contDiffAt n R.β α V B hr hrsmall hB)
  have he:=congrArg (fun L : (Tangent n) [×2]→L[ℝ] ℝ=>L ![A,C]) hh
  simpa only [_root_.add_apply,iteratedFDeriv_two_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one] using he

def priorEntryBudget : ℝ :=
  24+9216/centerGap*Real.exp (WilsonPosteriorSpatial.updateRate/2)

def entryBudget : ℝ := priorEntryBudget+
  2*(sharpHessianUpper+9648)*Real.exp (8*WilsonPosteriorSpatial.spatialRate)

def rowBudget : ℝ :=
  49*entryBudget*exponentialVolumeBound 4 WilsonPosteriorSpatial.spatialRate

lemma priorEntryBudget_pos : 0<priorEntryBudget := by
  unfold priorEntryBudget
  positivity [centerGap_pos]

lemma entryBudget_pos : 0<entryBudget := by
  unfold entryBudget sharpHessianUpper
  positivity [priorEntryBudget_pos]

lemma rowBudget_pos : 0<rowBudget := by
  unfold rowBudget
  have hv:=WilsonKineticCalibration.exponentialVolumeBound_ge_one WilsonPosteriorSpatial.spatialRate_pos
  positivity [entryBudget_pos]

lemma prior_hessian_decay (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    (V : Field n) (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (B : Tangent n) {r : ℝ} (hr : 0≤r) (hr1 : r≤1) (hrsmall : r≤centerGap/2304)
    (hB : ∀i,‖B i‖≤r) (hR : 2*R.r≤1) (hb : ∀i∉R.region,‖R.exterior i‖≤1)
    (i k : RootIndex n) (a b : Vector) :
    |fderiv ℝ (fderiv ℝ (fun X=>-Real.log (prior R hn (rootedChart n V X)))) B
      (Pi.single i a) (Pi.single k b)|≤
      (R.β*priorEntryBudget*Real.exp (-(2*WilsonPosteriorSpatial.spatialRate)*
        dist (rootOrigin n i) (rootOrigin n k)))*‖a‖*‖b‖ := by
  apply ExponentialHessianLocalization.bilinear_single_bound_of_unit
  intro u v hu hv
  rw [prior_hessian_entry R hn V hbase]
  have hX:=rootChartL_bound R hn hr B hB
  have hW (l : Link 4 R.n) :
      ‖quaternion (R.retained l)-quaternion (chartField R (rootChartL R hn B) l)‖≤r := by
    rw [norm_sub_rev]
    exact (chartField_chord R _ l).trans (hX l)
  have h:=WilsonOutputSpatial.entry_decay R hr hrsmall _ hW (fun l=>(hX l).trans hr1)
    hR hb (rootLink R hn i) (rootLink R hn k) u v hu hv
  have hβ : 0≤R.β:=by linarith [R.coupling]
  have hd:=rootLink_dist_le R hn i k
  have hcontact : (if rootLink R hn i=rootLink R hn k then 24*R.β else 0)≤
      24*R.β*Real.exp (-(2*WilsonPosteriorSpatial.spatialRate)*dist (rootOrigin n i) (rootOrigin n k)) := by
    split_ifs with hi
    · rw [hi,dist_self] at hd
      have hz:=le_antisymm hd dist_nonneg
      simp only [hz,mul_zero,Real.exp_zero,mul_one,le_refl]
    · positivity
  have hexp : Real.exp (-(2*WilsonPosteriorSpatial.spatialRate)*dist (rootLink R hn i) (rootLink R hn k))≤
      Real.exp (-(2*WilsonPosteriorSpatial.spatialRate)*dist (rootOrigin n i) (rootOrigin n k)) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left hd (by linarith [WilsonPosteriorSpatial.spatialRate_pos])
  exact h.trans ((add_le_add hcontact (mul_le_mul_of_nonneg_left hexp
    (by positivity [centerGap_pos]))).trans_eq (by unfold priorEntryBudget;ring))

/-- The actual generated prior, normalized kernel and Haar contacts all
have a common summable spatial majorant. -/
theorem hessian_decay (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    {α : ℝ} (hα : 0≤α) (hα8 : α≤8) (V : Field n)
    (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (B : Tangent n) {r : ℝ} (hr : 0≤r) (hr66 : r≤1/66) (hrsmall : r≤centerGap/2304)
    (hB : ∀i,‖B i‖≤r) (hR : 2*R.r≤1) (hb : ∀i∉R.region,‖R.exterior i‖≤1)
    (i k : RootIndex n) (a b : Vector) :
    |fderiv ℝ (fderiv ℝ (hamiltonian R hn (α*R.β) V)) B
      (Pi.single i a) (Pi.single k b)|≤
      (R.β*entryBudget*Real.exp (-(2*WilsonPosteriorSpatial.spatialRate)*
        dist (rootOrigin n i) (rootOrigin n k)))*‖a‖*‖b‖ := by
  rw [hamiltonian_hessian_split R hn α V hbase B _ _ hr hr66 hB]
  have hp:=prior_hessian_decay R hn V hbase B hr (by linarith) hrsmall hB hR hb i k a b
  have hk:=chartCorrection_hessian_entry n hα hα8 R.coupling hr hr66 V B hB i k a b
  have hβ : 0≤R.β:=by linarith [R.coupling]
  have hK : 0≤2*R.β*(sharpHessianUpper+9648) := by unfold sharpHessianUpper;positivity
  have he : (if dist (rootOrigin n i) (rootOrigin n k)≤4 then 2*R.β*(sharpHessianUpper+9648) else 0)≤
      (2*R.β*(sharpHessianUpper+9648))*Real.exp (8*WilsonPosteriorSpatial.spatialRate)*
        Real.exp (-(2*WilsonPosteriorSpatial.spatialRate)*dist (rootOrigin n i) (rootOrigin n k)) := by
    split_ifs with hd
    · rw [mul_assoc (2*R.β*(sharpHessianUpper+9648)),←Real.exp_add]
      exact le_mul_of_one_le_right hK (Real.one_le_exp (by
        nlinarith only [hd,WilsonPosteriorSpatial.spatialRate_pos]))
    · positivity
  have hh:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (norm_nonneg a)) (norm_nonneg b)
  exact (abs_add_le _ _).trans ((add_le_add hp (hk.trans hh)).trans_eq (by unfold entryBudget;ring))

lemma majorant_weighted_row (n : ℕ) (β : ℝ) (hβ : 0≤β) (i : RootIndex n) :
    (∑k,(β*entryBudget*Real.exp (-(2*WilsonPosteriorSpatial.spatialRate)*dist (rootOrigin n i) (rootOrigin n k)))*
      Real.exp (WilsonPosteriorSpatial.spatialRate*dist (rootOrigin n i) (rootOrigin n k)))≤β*rowBudget := by
  have he (d : ℝ) : (β*entryBudget*Real.exp (-(2*WilsonPosteriorSpatial.spatialRate)*d))*
      Real.exp (WilsonPosteriorSpatial.spatialRate*d)=β*entryBudget*Real.exp (-WilsonPosteriorSpatial.spatialRate*d) := by
    rw [mul_assoc,←Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left
    (WilsonConditionalCenter.root_weight_sum n i WilsonPosteriorSpatial.spatialRate_pos)
    (mul_nonneg hβ entryBudget_pos.le)).trans_eq (by unfold rowBudget;ring)

/-- Uniform row bound with independent column directions. -/
theorem hessian_weighted_row (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    {α : ℝ} (hα : 0≤α) (hα8 : α≤8) (V : Field n)
    (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (B : Tangent n) {r : ℝ} (hr : 0≤r) (hr66 : r≤1/66) (hrsmall : r≤centerGap/2304)
    (hB : ∀i,‖B i‖≤r) (hR : 2*R.r≤1) (hb : ∀i∉R.region,‖R.exterior i‖≤1)
    (i : RootIndex n) (a : Vector) (ha : ‖a‖≤1) (b : Tangent n) (hb' : ∀k,‖b k‖≤1) :
    (∑k,Real.exp (WilsonPosteriorSpatial.spatialRate*dist (rootOrigin n i) (rootOrigin n k))*
      |fderiv ℝ (fderiv ℝ (hamiltonian R hn (α*R.β) V)) B (Pi.single i a) (Pi.single k (b k))|)≤
      R.β*rowBudget := by
  have hβ : 0≤R.β:=by linarith [R.coupling]
  refine (Finset.sum_le_sum (fun k _=>?_)).trans (majorant_weighted_row n R.β hβ i)
  have h:=hessian_decay R hn hα hα8 V hbase B hr hr66 hrsmall hB hR hb i k a (b k)
  have hC : 0≤R.β*entryBudget*Real.exp (-(2*WilsonPosteriorSpatial.spatialRate)*dist (rootOrigin n i) (rootOrigin n k)) :=
    by positivity [entryBudget_pos]
  have hm:=mul_le_mul (mul_le_mul_of_nonneg_left ha hC) (hb' k) (norm_nonneg _) (by simpa using hC)
  simp only [mul_one] at hm
  exact (mul_le_mul_of_nonneg_left (h.trans hm) (Real.exp_pos _).le).trans_eq (mul_comm _ _)

def localizationRate : ℝ := min (WilsonPosteriorSpatial.spatialRate/2)
  (WilsonPosteriorSpatial.spatialRate*WilsonCurvedReserve.conditionalRate/(4*rowBudget))

lemma localizationRate_pos : 0<localizationRate := by
  unfold localizationRate
  exact lt_min (half_pos WilsonPosteriorSpatial.spatialRate_pos)
    (by positivity [WilsonPosteriorSpatial.spatialRate_pos,WilsonCurvedReserve.conditionalRate_pos,rowBudget_pos])

lemma localizationRate_le : localizationRate≤WilsonPosteriorSpatial.spatialRate := by
  exact (min_le_left _ _).trans (by linarith [WilsonPosteriorSpatial.spatialRate_pos])

lemma localizationRate_budget :
    (localizationRate/WilsonPosteriorSpatial.spatialRate)*rowBudget≤WilsonCurvedReserve.conditionalRate/4 := by
  have h:=min_le_right (WilsonPosteriorSpatial.spatialRate/2)
    (WilsonPosteriorSpatial.spatialRate*WilsonCurvedReserve.conditionalRate/(4*rowBudget))
  change localizationRate≤_ at h
  have hh:=(le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) rowBudget_pos)).mp h
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ WilsonPosteriorSpatial.spatialRate_pos).mpr
  nlinarith only [hh]

def weight (n : ℕ) (o i : RootIndex n) : ℝ :=
  Real.exp (-localizationRate*dist (rootOrigin n o) (rootOrigin n i))

def weightMass : ℝ := 49*exponentialVolumeBound 4 (2*localizationRate)

lemma weightMass_pos : 0<weightMass := by
  unfold weightMass
  have h:=WilsonKineticCalibration.exponentialVolumeBound_ge_one (mul_pos (by norm_num : (0:ℝ)<2) localizationRate_pos)
  positivity

lemma weight_mass_le (n : ℕ) (o : RootIndex n) : (∑i,(weight n o i)^2)≤weightMass := by
  have he (d : ℝ) : (Real.exp (-localizationRate*d))^2=Real.exp (-(2*localizationRate)*d) := by
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [weight,he]
  exact WilsonConditionalCenter.root_weight_sum n o (mul_pos (by norm_num) localizationRate_pos)

/-- The existing curved counting gap remains positive after spatial
localization of the actual current conditional. -/
theorem weighted_hessian {p : ℝ} (hp : 0≤p)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {α : ℝ} (hα4 : 4≤α) (hα8 : α≤8)
    (V : Field n) (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : WilsonCurvedReserve.thermalThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hb : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (B A : Tangent n) {r : ℝ} (hr : 0≤r) (hrwindow : r≤p/Real.sqrt R.β)
    (hrsmall : r≤centerGap/2304) (hB : ∀i,‖B i‖≤r) (o : RootIndex n) :
    (WilsonCurvedReserve.conditionalRate/4*R.β)*mass (scale (weight n o) A)≤
      fderiv ℝ (fderiv ℝ (hamiltonian R hn (α*R.β) V)) B A
        (scale (fun i=>(weight n o i)^2) A) := by
  let : PseudoMetricSpace (RootIndex n):=PseudoMetricSpace.induced (rootOrigin n) inferInstance
  let D:=fderiv ℝ (fderiv ℝ (hamiltonian R hn (α*R.β) V)) B
  let a (i k : RootIndex n):=R.β*entryBudget*Real.exp (-(2*WilsonPosteriorSpatial.spatialRate)*dist (rootOrigin n i) (rootOrigin n k))
  have hβ0 : 0≤R.β:=by linarith [R.coupling]
  have hw:=WilsonCurrentSources.thermal_window_le hp R hβ
  have hB' (i : RootIndex n):= (hB i).trans hrwindow
  have hr66:=hrwindow.trans hw
  have hbb (i : RootIndex R.n) (hi : i∉R.region) : ‖R.exterior i‖≤1:=
    (hb i hi).trans (hw.trans (by norm_num))
  have hR : 2*R.r≤1:=hradius.trans (hw.trans (by norm_num))
  have hrow (i : RootIndex n) : (∑k,a i k*Real.exp (WilsonPosteriorSpatial.spatialRate*dist i k))≤R.β*rowBudget:=
    majorant_weighted_row n R.β hβ0 i
  have hcol (k : RootIndex n) : (∑i,a i k*Real.exp (WilsonPosteriorSpatial.spatialRate*dist i k))≤R.β*rowBudget := by
    simpa only [a,dist_comm] using hrow k
  have hgap:=WilsonCurrentSources.hamiltonian_curvature_lower hp R hn hα4 hα8 V hbase
    hparam hreg hβ hcutoff hradius hb B (scale (weight n o) A) hB'
  have hh:=ExponentialHessianLocalization.weighted_coercivity D a o A
    localizationRate_pos.le WilsonPosteriorSpatial.spatialRate_pos localizationRate_le
    (fun i k=>by dsimp only [a];positivity [entryBudget_pos]) hrow hcol
    (fun i k=>hessian_decay R hn (by linarith) hα8 V hbase B hr hr66 hrsmall hB hR hbb i k (A i) (A k)) hgap
  change (WilsonCurvedReserve.conditionalRate/2*R.β-
    (localizationRate/WilsonPosteriorSpatial.spatialRate)*(R.β*rowBudget))*mass (scale (weight n o) A)≤_
    at hh
  have hbudget:=mul_le_mul_of_nonneg_right localizationRate_budget hβ0
  have hcoef : WilsonCurvedReserve.conditionalRate/4*R.β≤
      WilsonCurvedReserve.conditionalRate/2*R.β-
        (localizationRate/WilsonPosteriorSpatial.spatialRate)*(R.β*rowBudget) := by nlinarith only [hbudget]
  have hnorm : ‖B‖<1 := ((pi_norm_le_iff_of_nonneg hr).mpr hB).trans_lt (hr66.trans_lt (by norm_num))
  have hsym:=(WilsonCurrentSources.hamiltonian_smooth_at R hn (α*R.β) V hbase B hnorm).isSymmSndFDerivAt (by norm_num)
  rw [hsym.eq] at hh
  exact (mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg (fun _ _=>sq_nonneg _))).trans hh

def centerConstant : ℝ := (192/WilsonCurvedReserve.conditionalRate)*Real.sqrt weightMass

lemma centerConstant_pos : 0<centerConstant := by
  unfold centerConstant
  positivity [WilsonCurvedReserve.conditionalRate_pos,weightMass_pos]

/-- Every constrained minimum is located by the actual generated-prior
force. The bound does not assume stationarity or an interior minimum. -/
theorem minimum_bound {p : ℝ} (hp : 0≤p)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {α : ℝ} (hα4 : 4≤α) (hα8 : α≤8)
    (V : Field n) (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : WilsonCurvedReserve.thermalThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hbext : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    {r r₁ : ℝ} (hr : 0≤r) (hrwindow : r≤p/Real.sqrt R.β) (hrsmall : r≤centerGap/2304)
    (hr₁ : 0≤r₁) (hr₁1 : r₁≤1) (hR : R.r≤r₁) (hb₁ : ∀i∉R.region,‖R.exterior i‖≤r₁)
    (B : Tangent n) (hB : B∈Metric.closedBall 0 r)
    (hmin : IsMinOn (hamiltonian R hn (α*R.β) V) (Metric.closedBall 0 r) B)
    (o : RootIndex n) : ‖B o‖≤centerConstant*r₁ := by
  have hβ0 : 0<R.β:=by linarith [R.coupling]
  have hgapPos:=WilsonCurvedReserve.conditionalRate_pos
  have hw:=WilsonCurrentSources.thermal_window_le hp R hβ
  have hBB (i : RootIndex n) : ‖B i‖≤r:=
    (norm_le_pi_norm B i).trans (by simpa only [Metric.mem_closedBall,dist_zero_right] using hB)
  have htB (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (i : RootIndex n) : ‖(t • B) i‖≤r := by
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hBB i)
  have hnorm (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ‖t • B‖<1 :=
    ((pi_norm_le_iff_of_nonneg hr).mpr (htB t ht)).trans_lt ((hrwindow.trans hw).trans_lt (by norm_num))
  have hs (i : RootIndex n) : 0≤weight n o i:=(Real.exp_pos _).le
  have hs1 (i : RootIndex n) : weight n o i≤1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr localizationRate_pos.le) dist_nonneg)
  have hgrad:=weighted_gradient_lower (hamiltonian R hn (α*R.β) V) (weight n o) B
    (fun t ht=>WilsonCurrentSources.hamiltonian_smooth_at R hn (α*R.β) V hbase _ (hnorm t ht))
    (fun t ht=>weighted_hessian hp R hn hα4 hα8 V hbase hparam hreg hβ hcutoff hradius
      hbext (t • B) B hr hrwindow hrsmall (htB t ht) o)
  have hforce : |fderiv ℝ (hamiltonian R hn (α*R.β) V) 0
      (scale (fun i=>(weight n o i)^2) B)|≤(48*R.β*r₁)*∑i,(weight n o i)^2*‖B i‖ := by
    have h:=current_force_bound R hn (s:=α*R.β) (by positivity) V hbase hr₁ hr₁1 hR hb₁
      (scale (fun i=>(weight n o i)^2) B)
    simpa only [scale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (weight n o _))] using h
  have hnB : ‖B‖<1:=by simpa using hnorm 1 (by simp)
  have hstat:=weighted_stationary_of_isMinOn_closedBall (hamiltonian R hn (α*R.β) V)
    (weight n o) B hr hs hs1 hB hmin
    ((WilsonCurrentSources.hamiltonian_smooth_at R hn (α*R.β) V hbase B hnB).differentiableAt (by norm_num))
  have hmass:=mass_le_of_weighted_stationary (hamiltonian R hn (α*R.β) V) (weight n o) B
    (show 0<WilsonCurvedReserve.conditionalRate/4*R.β by positivity) hs hgrad hforce hstat
  have hsingle : ‖B o‖^2≤mass (scale (weight n o) B) := by
    have h:=Finset.single_le_sum (fun i (_ : i∈(univ : Finset (RootIndex n)))=>
      sq_nonneg ‖scale (weight n o) B i‖) (mem_univ o)
    simpa only [mass,scale,weight,dist_self,mul_zero,Real.exp_zero,one_smul] using h
  have hboth : (WilsonCurvedReserve.conditionalRate/4*R.β)^2*‖B o‖^2≤
      (48*R.β*r₁)^2*weightMass :=
    (mul_le_mul_of_nonneg_left hsingle (sq_nonneg _)).trans
      (hmass.trans (mul_le_mul_of_nonneg_left (weight_mass_le n o) (sq_nonneg _)))
  have hcancel : WilsonCurvedReserve.conditionalRate^2*‖B o‖^2≤(192*r₁)^2*weightMass := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hβ0)).mp
    nlinarith only [hboth]
  have hC : (WilsonCurvedReserve.conditionalRate*(centerConstant*r₁))^2=(192*r₁)^2*weightMass := by
    unfold centerConstant
    field_simp [hgapPos.ne']
    rw [Real.sq_sqrt weightMass_pos.le]
    ring
  have hh : (WilsonCurvedReserve.conditionalRate*‖B o‖)^2≤
      (WilsonCurvedReserve.conditionalRate*(centerConstant*r₁))^2 := by
    rw [hC,mul_pow]
    exact hcancel
  have hh':=(sq_le_sq₀ (mul_nonneg hgapPos.le (norm_nonneg _))
    (mul_nonneg hgapPos.le (mul_nonneg centerConstant_pos.le hr₁))).mp hh
  exact (mul_le_mul_iff_right₀ hgapPos).mp hh'

lemma selectedEnergy_bound (n : ℕ) (V : Field n) {θ r : ℝ} (hθ : 0≤θ) (hr : 0≤r)
    (hV : ∀q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i=>V (linkAt q i)))-1‖≤θ)
    (B : Tangent n) (hB : ∀i,‖B i‖≤r) (T : Finset (Plaquette 4 (doubleIndex n))) :
    WilsonConditionalSources.selectedEnergy n V T B≤(1/2:ℝ)*(θ+4*r)^2*(T.card:ℝ) := by
  have hpoint (q : Plaquette 4 (doubleIndex n)) :
      SU2WilsonAveragedSmallFieldVariance.finePlaquetteMark n 0 V q B≤(1/2:ℝ)*(θ+4*r)^2 := by
    have hc:=WilsonConditionalSourceVariance.plaquette_chord_le n V B 0 q
    have hsum : (∑i : Fin 4,‖WilsonCycleSecondResponse.rootCoordinateL n (linkAt q i) (B-0)‖)≤4*r := by
      calc
        _≤∑_i : Fin 4,r := by
          apply Finset.sum_le_sum
          intro i _
          simp only [sub_zero]
          exact rootVectorL_bound n hr B hB (linkAt q i)
        _=_:=by simp
    have hbase:=WilsonConditionalKinetic.fine_reference_chord V hθ hV q
    have hnorm : ‖quaternion (holonomy (fun i=>rootedChart n V B (linkAt q i)))-1‖≤θ+4*r := by
      have htri:=norm_sub_le_norm_sub_add_norm_sub
        (quaternion (holonomy (fun i=>rootedChart n V B (linkAt q i))))
        (quaternion (holonomy (fun i=>rootedChart n V 0 (linkAt q i)))) (1:ℍ)
      simp only [rootedChart_zero] at htri hc
      linarith [hc.trans hsum]
    have hh:=pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [norm_quaternion_sub_one_sq] at hh
    change SU2WilsonBlockIntegration.potential (holonomy
      (fun i=>rootedChart n V B (linkAt q i)))≤_
    linarith only [hh]
  exact (Finset.sum_le_sum (fun q (_ : q∈T)=>hpoint q)).trans_eq (by
    simp only [Finset.sum_const,nsmul_eq_mul];ring)

/-- The source at the unsourced minimum is bounded by a physical
curvature baseline and the generated-prior displacement. -/
theorem minimum_source_bound {p : ℝ} (hp : 0≤p)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {α : ℝ} (hα4 : 4≤α) (hα8 : α≤8)
    (V : Field n) (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : WilsonCurvedReserve.thermalThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hbext : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    {r r₁ : ℝ} (hr : 0≤r) (hrwindow : r≤p/Real.sqrt R.β) (hrsmall : r≤centerGap/2304)
    (hr₁ : 0≤r₁) (hr₁1 : r₁≤1) (hR : R.r≤r₁) (hb₁ : ∀i∉R.region,‖R.exterior i‖≤r₁)
    (B : Tangent n) (hB : B∈Metric.closedBall 0 r)
    (hmin : IsMinOn (hamiltonian R hn (α*R.β) V) (Metric.closedBall 0 r) B)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    WilsonConditionalSources.selectedEnergy n V T B≤
      (1/2:ℝ)*(p/Real.sqrt R.β+4*centerConstant*r₁)^2*(T.card:ℝ) := by
  have hm:=minimum_bound hp R hn hα4 hα8 V hbase hparam hreg hβ hcutoff hradius hbext
    hr hrwindow hrsmall hr₁ hr₁1 hR hb₁ B hB hmin
  have hs:=selectedEnergy_bound n V (by positivity) (mul_nonneg centerConstant_pos.le hr₁)
    (WilsonCurvedReserve.regular_plaquette_bound V _ hreg) B hm T
  simpa only [mul_assoc] using hs

/-- The complete classical minimum cost of a fresh source insertion.
The fluctuation partition ratio is a separate quantity. -/
theorem minimum_drop_bound {p : ℝ} (hp : 0≤p)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {α : ℝ} (hα4 : 4≤α) (hα8 : α≤8)
    (V : Field n) (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : WilsonCurvedReserve.thermalThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hbext : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    {r r₁ : ℝ} (hr : 0≤r) (hrwindow : r≤p/Real.sqrt R.β) (hrsmall : r≤centerGap/2304)
    (hr₁ : 0≤r₁) (hr₁1 : r₁≤1) (hR : R.r≤r₁) (hb₁ : ∀i∉R.region,‖R.exterior i‖≤r₁)
    (T : Finset (Plaquette 4 (doubleIndex n))) {u : ℝ}
    (hu0 : 0≤u) (hu : u≤WilsonCurrentSources.sourceRate)
    (b c : Tangent n) (hb : b∈Metric.closedBall 0 r) (hc : c∈Metric.closedBall 0 r)
    (hminb : IsMinOn (WilsonCurrentSources.sourceHamiltonian R hn (α*R.β) V T 0) (Metric.closedBall 0 r) b)
    (hminc : IsMinOn (WilsonCurrentSources.sourceHamiltonian R hn (α*R.β) V T u) (Metric.closedBall 0 r) c) :
    WilsonCurrentSources.sourceHamiltonian R hn (α*R.β) V T 0 b-
      WilsonCurrentSources.sourceHamiltonian R hn (α*R.β) V T u c≤
        (403/804:ℝ)*u*R.β*(p/Real.sqrt R.β+4*centerConstant*r₁)^2*(T.card:ℝ) := by
  have hmin0 : IsMinOn (hamiltonian R hn (α*R.β) V) (Metric.closedBall 0 r) b := by
    have he : WilsonCurrentSources.sourceHamiltonian R hn (α*R.β) V T 0=hamiltonian R hn (α*R.β) V := by
      funext X
      simp only [WilsonCurrentSources.sourceHamiltonian,zero_mul,sub_zero]
    rwa [he] at hminb
  have hsource:=minimum_source_bound hp R hn hα4 hα8 V hbase hparam hreg hβ hcutoff hradius hbext
    hr hrwindow hrsmall hr₁ hr₁1 hR hb₁ b hb hmin0 T
  have hdrop:=(WilsonCurrentMinima.minimum_drop_calibrated hp R hn hα4 hα8 V hbase
    hparam hreg hβ hcutoff hradius hbext T hu0 hu hr hrwindow b c hb hc hminb hminc).2
  have hβ0 : 0≤R.β:=by linarith [R.coupling]
  calc
    _≤(403/402:ℝ)*(u*R.β*WilsonConditionalSources.selectedEnergy n V T b):=hdrop
    _≤(403/402:ℝ)*(u*R.β*((1/2:ℝ)*(p/Real.sqrt R.β+4*centerConstant*r₁)^2*(T.card:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsource (mul_nonneg hu0 hβ0)) (by norm_num)
    _=_:=by ring

end Mettapedia.QuantumTheory.YangMills.WilsonCurrentSpatial
