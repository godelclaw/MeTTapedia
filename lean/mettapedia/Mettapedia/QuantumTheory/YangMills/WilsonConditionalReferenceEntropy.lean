import Mettapedia.QuantumTheory.YangMills.WilsonConditionalReferenceSource
import Mettapedia.Analysis.ParametricMinimum

/-!
# Normalized entropy of the fixed positive Wilson reference source

The actual selected kinetic reference is integrated under its own tilted
primitive Wilson conditional law. Mean estimates are taken about that
law's moving minimum. The source partition comparison retains the exact
minimum shift; it neither identifies that shift with a retained reference
term nor reconstructs the large-field complement or a generated action.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalReferenceEntropy
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedBlock SU2WilsonAveragedRooted
open SU2WilsonAveragedSmallFieldVariance SU2WilsonAveragedRegional SU2WilsonBlockIntegration
open WilsonConditionalKinetic WilsonConditionalCenter WilsonKineticReference
open WilsonConditionalReference WilsonConditionalReferenceSource
open Mettapedia.ProbabilityTheory.LocalConvexity

def sourcePlaquetteMeanBudget : ℝ := WilsonConditionalResponse.markMeanBudget
  sourceMeanBiasBudget (fluctuationEntropy)
attribute [local irreducible] WilsonKineticResponse.sourceRate in
lemma sourcePlaquetteMeanBudget_pos : 0 < sourcePlaquetteMeanBudget := by
  unfold sourcePlaquetteMeanBudget WilsonConditionalResponse.markMeanBudget
  positivity [sourceMeanBiasBudget_pos,fluctuationEntropy_pos]

/-- Any selected physical Wilson marks have a uniform beta-scaled mean
bias under the actual sourced law, about its actual stationary minimum. -/
theorem source_wilson_mark_mean_le (n j : ℕ) {α β p t : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (ht0 : 0 ≤ t) (ht : t ≤ WilsonKineticResponse.sourceRate)
    (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b : Tangent n)
    (hb : ‖b‖ ≤ calibratedRadius/2) (hstat : fderiv ℝ (referenceSourceHamiltonian n j β α V T t) b=0) :
    ∀ P : Finset (Plaquette 4 (doubleIndex n)),
      β*|(∫ X : Tangent n,(∑ q ∈ P,finePlaquetteMark n 0 V q X)
        ∂((volume.restrict (Metric.closedBall 0 calibratedRadius)).tilted
          (fun X => -referenceSourceHamiltonian n j β α V T t X)))-∑ q ∈ P,finePlaquetteMark n 0 V q b| ≤
            sourcePlaquetteMeanBudget*(P.card : ℝ) := by
  let H := referenceSourceHamiltonian n j β α V T t
  let K := Metric.closedBall (0 : Tangent n) calibratedRadius
  let μ := (volume.restrict K).tilted (fun X => -H X)
  have : IsProbabilityMeasure μ := source_chart_probability n j β α V T t
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hβ
  have hK : IsCompact K := isCompact_closedBall _ _
  have hbn : ‖b‖ ≤ calibratedRadius := hb.trans (div_le_self calibratedRadius_pos.le (by norm_num : (1:ℝ) ≤ 2))
  have hmem : ∀ᵐ X ∂μ,∀ i,‖X i‖ ≤ 1 := by
    apply (tilted_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with X hX
    have hn : ‖X‖ ≤ calibratedRadius := by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hX
    intro i
    exact ((norm_le_pi_norm X i).trans hn).trans ((min_le_left _ _).trans (by norm_num))
  have hb66 (i : RootIndex n) : ‖b i‖ ≤ (1/66:ℝ) :=
    ((norm_le_pi_norm b i).trans hbn).trans (min_le_left _ _)
  have himark (q : Plaquette 4 (doubleIndex n)) :
      Integrable (fun X : Tangent n => finePlaquetteMark n 0 V q X) μ :=
    (Mettapedia.ProbabilityTheory.LogConcave.memLp_tilted_compact volume (fun X => -H X)
      _ (contDiff_finePlaquetteMark n 0 V q).continuous hK 1).integrable le_rfl
  have hiD (S : Finset (RootIndex n)) : Integrable (fun X => ∑ i ∈ S,‖X i-b i‖^2) μ :=
    (Mettapedia.ProbabilityTheory.LogConcave.memLp_tilted_compact volume (fun X => -H X)
      _ (by fun_prop) hK 1).integrable le_rfl
  have hMD (S : Finset (RootIndex n)) : (∫ X,∑ i ∈ S,‖X i-b i‖^2 ∂μ) ≤
      (fluctuationEntropy)*(S.card : ℝ)/β := by
    rw [Mettapedia.ProbabilityTheory.LogConcave.integral_tilted_neg]
    exact source_second_moment_le n j hα4 hα8 hp hβ hlarge ht0 ht V hV T b hbn hstat S
  exact WilsonConditionalResponse.selected_wilson_mean_le n V μ b hβ0
    fluctuationEntropy_pos.le hb66 hmem
    (source_chart_displacement_integrable n j β α V T t b) himark hiD hMD
    (source_mean_norm_le n j hα4 hα8 hp hβ hlarge ht0 ht V hV T b hb hstat)



def pairMeanBudget : ℝ := (3*WilsonKineticResponse.pairResponseBudget 1)*sourceMeanBiasBudget+
  (9*WilsonKineticResponse.pairResponseBudget 3)*fluctuationEntropy

attribute [local irreducible] WilsonKineticResponse.sourceRate in
lemma pairMeanBudget_nonneg : 0≤pairMeanBudget := by
  have h1 : 0≤WilsonKineticResponse.pairResponseBudget 1 := by
    unfold WilsonKineticResponse.pairResponseBudget
    positivity [WilsonKineticResponse.responseOrder_pos 1]
  have h3 : 0≤WilsonKineticResponse.pairResponseBudget 3 := by
    unfold WilsonKineticResponse.pairResponseBudget
    positivity [WilsonKineticResponse.responseOrder_pos 3]
  unfold pairMeanBudget
  positivity [sourceMeanBiasBudget_pos,fluctuationEntropy_pos]

/-- The ordered-pair reference terms have a normalized mean
bias proportional to the number of tested anchors. The test anchors may
differ from the anchors defining the source law. -/
theorem source_pair_mean_le (n j : ℕ) {α β p t : ℝ}
    (hα4 : 4≤α) (hα8 : α≤8) (hp : 0≤p) (hβ : 1≤β)
    (hlarge : thermalThreshold 4 p≤β) (ht0 : 0≤t) (ht : t≤WilsonKineticResponse.sourceRate)
    (V : Field n)
    (hV : ∀ q : Plaquette 4 n,‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖≤p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b : Tangent n)
    (hb : ‖b‖≤calibratedRadius/2) (hstat : fderiv ℝ (referenceSourceHamiltonian n j β α V T t) b=0)
    (P : Finset (Plaquette 4 (doubleIndex n))) :
    β*|(∫ X : Tangent n,pairEnergy n j V P X
      ∂((volume.restrict (Metric.closedBall 0 calibratedRadius)).tilted
        (fun X => -referenceSourceHamiltonian n j β α V T t X)))-pairEnergy n j V P b|≤
      pairMeanBudget*(P.card:ℝ) := by
  let H := referenceSourceHamiltonian n j β α V T t
  let K := Metric.closedBall (0 : Tangent n) calibratedRadius
  let μ := (volume.restrict K).tilted (fun X => -H X)
  let F := pairEnergy n j V P
  let D : Tangent n→L[ℝ] ℝ := fderiv ℝ F b
  let G (X : Tangent n) := 9*pairSquareForm n j P 2 (X-b)
  have : IsProbabilityMeasure μ := source_chart_probability n j β α V T t
  have hβ0 : 0<β := by linarith only [hβ]
  have hK : IsCompact K := isCompact_closedBall _ _
  have hbn : ‖b‖≤calibratedRadius := hb.trans (by linarith only [calibratedRadius_pos])
  have hb1 (i : RootIndex n) : ‖b i‖≤1 :=
    ((norm_le_pi_norm b i).trans hbn).trans ((min_le_left _ _).trans (by norm_num))
  have hiF : Integrable F μ :=
    (Mettapedia.ProbabilityTheory.LogConcave.memLp_tilted_compact volume (fun X => -H X)
      F (contDiff_pairEnergy n j V P).continuous hK 1).integrable le_rfl
  have hG : Continuous G := by unfold G pairSquareForm;fun_prop
  have hiG : Integrable G μ :=
    (Mettapedia.ProbabilityTheory.LogConcave.memLp_tilted_compact volume (fun X => -H X) G hG hK 1).integrable le_rfl
  have hiδ := source_chart_displacement_integrable n j β α V T t b
  have hiS (S : Finset (RootIndex n)) : Integrable (fun X : Tangent n => ∑ i∈S,‖X i-b i‖^2) μ :=
    (Mettapedia.ProbabilityTheory.LogConcave.memLp_tilted_compact volume (fun X => -H X)
      _ (by fun_prop) hK 1).integrable le_rfl
  have hM (S : Finset (RootIndex n)) : (∫ X : Tangent n,∑ i∈S,‖X i-b i‖^2 ∂μ)≤
      (fluctuationEntropy/β)*(S.card:ℝ) := by
    rw [Mettapedia.ProbabilityTheory.LogConcave.integral_tilted_neg]
    exact (source_second_moment_le n j hα4 hα8 hp hβ hlarge ht0 ht V hV T b hbn hstat S).trans_eq (by ring)
  have hTaylor : ∀ᵐ X ∂μ,|F X-F b-D (X-b)|≤G X := by
    apply (tilted_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with X hX
    have hn : ‖X‖≤calibratedRadius := by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hX
    exact pairEnergy_value_remainder_local n j V P b X hb1 (fun i =>
      ((norm_le_pi_norm X i).trans hn).trans ((min_le_left _ _).trans (by norm_num)))
  have hGM : (∫ X,G X ∂μ)≤(9*WilsonKineticResponse.pairResponseBudget 3)*fluctuationEntropy*(P.card:ℝ)/β := by
    change (∫ X,9*pairSquareForm n j P 2 (X-b) ∂μ)≤_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (mean_pairSquareForm_le n j P 2 μ b
      (div_nonneg fluctuationEntropy_pos.le hβ0.le) hiS hM) (by norm_num : (0:ℝ)≤9)).trans_eq (by ring)
  have hh := Mettapedia.ProbabilityTheory.CompactGibbsLocalization.abs_mean_sub_value_le
    μ F G b D hiF hiδ hiG hTaylor hGM
  have hDf := pairEnergy_fderiv_bound n j V P b hb1
  have hmean := source_mean_norm_le n j hα4 hα8 hp hβ hlarge ht0 ht V hV T b hb hstat
  have hl := mul_le_mul hDf hmean (norm_nonneg _) ((norm_nonneg _).trans hDf)
  have hbound : |(∫ X,F X ∂μ)-F b|≤pairMeanBudget*(P.card:ℝ)/β :=
    hh.trans ((add_le_add hl le_rfl).trans_eq (by unfold pairMeanBudget;ring))
  exact (mul_le_mul_of_nonneg_left hbound hβ0.le).trans_eq (by field_simp [hβ0.ne'])

def referenceMeanBudget : ℝ := wilsonReserve*sourcePlaquetteMeanBudget+pairMeanBudget
attribute [local irreducible] WilsonKineticResponse.sourceRate in
lemma referenceMeanBudget_pos : 0<referenceMeanBudget :=
  add_pos_of_pos_of_nonneg (mul_pos wilsonReserve_pos sourcePlaquetteMeanBudget_pos) pairMeanBudget_nonneg

/-- The actual selected positive reference has a beta-scaled normalized
mean bias with one constant before volume, depth, source and test anchors. -/
theorem source_reference_mean_le (n j : ℕ) {α β p t : ℝ}
    (hα4 : 4≤α) (hα8 : α≤8) (hp : 0≤p) (hβ : 1≤β)
    (hlarge : thermalThreshold 4 p≤β) (ht0 : 0≤t) (ht : t≤WilsonKineticResponse.sourceRate)
    (V : Field n)
    (hV : ∀ q : Plaquette 4 n,‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖≤p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b : Tangent n)
    (hb : ‖b‖≤calibratedRadius/2) (hstat : fderiv ℝ (referenceSourceHamiltonian n j β α V T t) b=0)
    (P : Finset (Plaquette 4 (doubleIndex n))) :
    β*|(∫ X : Tangent n,energy j P (rootedChart n V X)
      ∂((volume.restrict (Metric.closedBall 0 calibratedRadius)).tilted
        (fun X => -referenceSourceHamiltonian n j β α V T t X)))-energy j P (rootedChart n V b)|≤
      referenceMeanBudget*(P.card:ℝ) := by
  let H := referenceSourceHamiltonian n j β α V T t
  let K := Metric.closedBall (0 : Tangent n) calibratedRadius
  let μ := (volume.restrict K).tilted (fun X => -H X)
  let W := WilsonConditionalSources.selectedEnergy n V P
  let Q := pairEnergy n j V P
  have hβ0 : 0≤β := by linarith only [hβ]
  have hK : IsCompact K := isCompact_closedBall _ _
  have hiW : Integrable W μ :=
    (Mettapedia.ProbabilityTheory.LogConcave.memLp_tilted_compact volume (fun X => -H X)
      W (WilsonConditionalSources.contDiff_selectedEnergy n V P).continuous hK 1).integrable le_rfl
  have hiQ : Integrable Q μ :=
    (Mettapedia.ProbabilityTheory.LogConcave.memLp_tilted_compact volume (fun X => -H X)
      Q (contDiff_pairEnergy n j V P).continuous hK 1).integrable le_rfl
  have he : (∫ X : Tangent n,energy j P (rootedChart n V X) ∂μ)-energy j P (rootedChart n V b)=
      wilsonReserve*((∫ X,W X ∂μ)-W b)+((∫ X,Q X ∂μ)-Q b) := by
    have heF := energy_eq_wilson_add_pairs n j V P
    rw [heF]
    change (∫ X : Tangent n,wilsonReserve*W X+Q X ∂μ)-energy j P (rootedChart n V b)=_
    rw [integral_add (hiW.const_mul wilsonReserve) hiQ,integral_const_mul]
    have heb : energy j P (rootedChart n V b)=wilsonReserve*W b+Q b := congrFun heF b
    rw [heb]
    ring
  have hw := source_wilson_mark_mean_le n j hα4 hα8 hp hβ hlarge ht0 ht V hV T b hb hstat P
  have hq := source_pair_mean_le n j hα4 hα8 hp hβ hlarge ht0 ht V hV T b hb hstat P
  change β*|(∫ X : Tangent n,energy j P (rootedChart n V X) ∂μ)-energy j P (rootedChart n V b)|≤_
  rw [he]
  have hbnd := mul_le_mul_of_nonneg_left (abs_add_le (wilsonReserve*((∫ X,W X ∂μ)-W b))
    ((∫ X,Q X ∂μ)-Q b)) hβ0
  rw [abs_mul,abs_of_pos wilsonReserve_pos] at hbnd
  change β*|(∫ X,W X ∂μ)-W b|≤sourcePlaquetteMeanBudget*(P.card:ℝ) at hw
  change β*|(∫ X,Q X ∂μ)-Q b|≤pairMeanBudget*(P.card:ℝ) at hq
  have hpaid := add_le_add (mul_le_mul_of_nonneg_left hw wilsonReserve_pos.le) hq
  unfold referenceMeanBudget
  nlinarith only [hbnd,hpaid]


lemma source_hessian_lower (n j : ℕ) {α β p t : ℝ}
    (hα4 : 4≤α) (hα8 : α≤8) (hp : 0≤p) (hβ : 1≤β)
    (hlarge : thermalThreshold 4 p≤β) (ht0 : 0≤t) (ht : t≤WilsonKineticResponse.sourceRate)
    (V : Field n) (B A : Tangent n) (hB : ∀ i,‖B i‖≤calibratedRadius)
    (hV : ∀ q : Plaquette 4 n,‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖≤p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    (β*centerGap/4)*mass A≤fderiv ℝ (fderiv ℝ (referenceSourceHamiltonian n j β α V T t)) B A A := by
  have hβ0 : 0<β := by linarith only [hβ]
  have hh := referenceSourceHamiltonian_hessian_lower n j hα4 hα8 hp hβ0 hlarge ht0 ht V B A hB hV T
  have hm : 0≤mass A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hc := mul_nonneg (mul_nonneg hβ0.le centerGap_pos.le) hm
  nlinarith only [hh,hc]

theorem source_centers_lipschitz (n j : ℕ) {α β p t u : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (ht0 : 0 ≤ t) (ht : t ≤ WilsonKineticResponse.sourceRate)
    (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b c : Tangent n)
    (hb : ‖b‖ ≤ calibratedRadius) (hc : ‖c‖ ≤ calibratedRadius)
    (hbstat : fderiv ℝ (referenceSourceHamiltonian n j β α V T t) b=0)
    (hcstat : fderiv ℝ (referenceSourceHamiltonian n j β α V T u) c=0) :
    ‖c-b‖ ≤ ((4*referenceFirstBudget)*(T.card : ℝ)/centerGap)*|u-t| := by
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hβ
  let A := c-b
  have hseg (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) (i : RootIndex n) :
      ‖(b+v • A) i‖ ≤ calibratedRadius :=
    Mettapedia.ProbabilityTheory.LogConcave.norm_affine_segment_le
      ((norm_le_pi_norm b i).trans hb) ((norm_le_pi_norm c i).trans hc) hv
  have heScale (v : Tangent n) : scale (fun _ : RootIndex n => (1:ℝ)) v=v := by
    funext i
    change (1:ℝ) • v i=v i
    exact one_smul ℝ (v i)
  have hg := weighted_gradient_lower_from (referenceSourceHamiltonian n j β α V T t) (fun _ => 1) b A
    (fun v hv => contDiffAt_referenceSourceHamiltonian n j β α V T t _ calibratedRadius_pos.le
      (min_le_left _ _) (hseg v hv))
    (fun v hv => by
      simpa only [one_pow,heScale] using
        source_hessian_lower n j hα4 hα8 hp hβ hlarge ht0 ht V _ A (hseg v hv) hV T)
  have hec : b+A=c := by dsimp only [A];abel
  rw [hec,hbstat] at hg
  simp only [heScale,one_pow,_root_.zero_apply,sub_zero] at hg
  have hcc (i : RootIndex n) : ‖c i‖ ≤ calibratedRadius := (norm_le_pi_norm c i).trans hc
  have he : fderiv ℝ (referenceSourceHamiltonian n j β α V T t) c A =
      (u-t)*β*fderiv ℝ (referenceEnergy n j V T) c A := by
    have h1 := referenceSourceHamiltonian_fderiv n j β α V T t c A hcc
    have h2 := referenceSourceHamiltonian_fderiv n j β α V T u c A hcc
    rw [hcstat] at h2
    simp only [_root_.zero_apply] at h2
    nlinarith only [h1,h2]
  rw [he] at hg
  have hf : (u-t)*β*fderiv ℝ (referenceEnergy n j V T) c A ≤
      |u-t| *β*((referenceFirstBudget*(T.card : ℝ))*‖A‖) :=
    (le_abs_self ((u-t)*β*fderiv ℝ (referenceEnergy n j V T) c A)).trans
    (by
      rw [abs_mul,abs_mul,abs_of_pos hβ0]
      exact mul_le_mul_of_nonneg_left
        (((fderiv ℝ (referenceEnergy n j V T) c).le_opNorm A).trans
          (mul_le_mul_of_nonneg_right (referenceEnergy_fderiv_bound n j V T c
            (fun i => (hcc i).trans (min_le_left _ _))) (norm_nonneg _)))
        (mul_nonneg (abs_nonneg _) hβ0.le))
  have hn := mul_le_mul_of_nonneg_left (norm_sq_le_mass A)
    (div_nonneg (mul_nonneg hβ0.le centerGap_pos.le) (by norm_num : (0:ℝ) ≤ 4))
  have hineq := hn.trans (hg.trans hf)
  have hcancel : (centerGap/4)*‖A‖^2 ≤ |u-t| *(referenceFirstBudget*(T.card : ℝ))*‖A‖ := by
    apply (mul_le_mul_iff_right₀ hβ0).mp
    nlinarith only [hineq]
  by_cases hz : A=0
  · rw [show c-b=A from rfl,hz,norm_zero]
    positivity [centerGap_pos,referenceFirstBudget_pos]
  · have hnorm : 0 < ‖A‖ := norm_pos_iff.mpr hz
    have hl : (centerGap/4)*‖A‖ ≤ |u-t| *(referenceFirstBudget*(T.card : ℝ)) := by
      apply (mul_le_mul_iff_right₀ hnorm).mp
      nlinarith only [hcancel]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ centerGap_pos).mpr
    change ‖A‖*centerGap ≤ _
    nlinarith only [hl]


def chartPartition (n j : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) : ℝ :=
  ∫ X : Tangent n in Metric.closedBall 0 calibratedRadius,Real.exp (-referenceSourceHamiltonian n j β α V T t X)

def chartMinimum (n j : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) : ℝ :=
  sInf (referenceSourceHamiltonian n j β α V T t '' Metric.closedBall 0 calibratedRadius)

lemma chartMinimum_eq (n j : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (b : Tangent n)
    (hb : b ∈ Metric.closedBall 0 calibratedRadius)
    (hmin : IsMinOn (referenceSourceHamiltonian n j β α V T t) (Metric.closedBall 0 calibratedRadius) b) :
    chartMinimum n j β α V T t=referenceSourceHamiltonian n j β α V T t b := by
  apply IsLeast.csInf_eq
  refine ⟨mem_image_of_mem _ hb,?_⟩
  rintro y ⟨X,hX,rfl⟩
  exact hmin hX

lemma log_chartPartition_hasDerivAt (n j : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) :
    HasDerivAt (fun u => Real.log (chartPartition n j β α V T u))
      (β*∫ X : Tangent n,referenceEnergy n j V T X
        ∂((volume.restrict (Metric.closedBall 0 calibratedRadius)).tilted
          (fun X => -referenceSourceHamiltonian n j β α V T t X))) t := by
  let H := hamiltonian n β α V
  let K := Metric.closedBall (0 : Tangent n) calibratedRadius
  let E (X : Tangent n) := β*referenceEnergy n j V T X
  have hH (X : Tangent n) (hX : ‖X‖ < (1/66:ℝ)) : ContDiffAt ℝ 1 H X :=
    (contDiffAt_hamiltonian n β α V X (by norm_num : (0:ℝ) ≤ 1/66) le_rfl
      (fun i => (norm_le_pi_norm X i).trans hX.le)).of_le (by norm_num)
  obtain ⟨J,hJ,hJe⟩ := Mettapedia.ProbabilityTheory.LogConcave.exists_contDiff_extension_ball H
    (r := (calibratedRadius+1/66)/2) (R := 1/66)
    (by linarith only [calibratedRadius_pos])
    (by linarith only [WilsonConditionalFluctuations.calibratedRadius_lt_smoothRadius]) hH
  have he (X : Tangent n) (hX : X ∈ K) : J X=H X := by
    have hn : ‖X‖ ≤ calibratedRadius := by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hX
    exact (hJe X (hn.trans_lt (by linarith only [WilsonConditionalFluctuations.calibratedRadius_lt_smoothRadius]))).self_of_nhds
  have hE : ContDiff ℝ 1 E := contDiff_const.mul ((contDiff_energy n j V T).of_le (by simp))
  have hK : IsCompact K := isCompact_closedBall _ _
  have hZe (u : ℝ) : chartPartition n j β α V T u=∫ X in K,Real.exp (-J X+u*E X) := by
    apply setIntegral_congr_fun hK.measurableSet
    intro X hX
    dsimp only
    rw [he X hX]
    congr 1
    unfold referenceSourceHamiltonian E H referenceEnergy
    ring
  have hd := Mettapedia.ProbabilityTheory.CompactGibbsLocalization.hasDerivAt_compact_source K hK J E hJ hE t
  have hd' : HasDerivAt (chartPartition n j β α V T)
      (∫ X in K,E X*Real.exp (-J X+t*E X)) t := by
    simpa only [funext hZe] using hd
  have hlog := hd'.log (source_chart_partition_pos n j β α V T t).ne'
  have hcoef : (∫ X in K,E X*Real.exp (-J X+t*E X))/(chartPartition n j β α V T t) =
      β*(∫ X : Tangent n,referenceEnergy n j V T X
        ∂((volume.restrict K).tilted (fun X => -referenceSourceHamiltonian n j β α V T t X))) := by
    rw [Mettapedia.ProbabilityTheory.LogConcave.integral_tilted_neg,←mul_div_assoc]
    change (∫ X in K,E X*Real.exp (-J X+t*E X))/(chartPartition n j β α V T t) =
      (β*(∫ X in K,referenceEnergy n j V T X*Real.exp (-referenceSourceHamiltonian n j β α V T t X)))/
        (chartPartition n j β α V T t)
    congr 1
    rw [←integral_const_mul]
    apply setIntegral_congr_fun hK.measurableSet
    intro X hX
    dsimp only
    rw [he X hX]
    have heExp : -H X+t*E X= -referenceSourceHamiltonian n j β α V T t X := by unfold H E referenceSourceHamiltonian referenceEnergy;ring
    rw [heExp]
    dsimp only [E]
    ring
  rwa [hcoef] at hlog

/-- The normalized regular-chart source entropy, with the exact movement
of the actual minimum retained. Constants precede the volume, background
and selected plaquettes. This does not reconstruct the chart complement. -/
theorem abs_log_partition_add_minimum_sub_le (p : ℝ) (hp : 0 ≤ p) {β α σ : ℝ}
    (hβ : sourceCenterThreshold p ≤ β) (hα4 : 4 ≤ α) (hα8 : α ≤ 8)
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ WilsonKineticResponse.sourceRate) (n j : ℕ) (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    |Real.log (chartPartition n j β α V T σ)-Real.log (chartPartition n j β α V T 0)-
      (chartMinimum n j β α V T 0-chartMinimum n j β α V T σ)| ≤
        referenceMeanBudget*σ*(T.card : ℝ) := by
  let I := Icc (0:ℝ) WilsonKineticResponse.sourceRate
  let K := Metric.closedBall (0 : Tangent n) calibratedRadius
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hβ1
  have hlarge : thermalThreshold 4 p ≤ β :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hex (u : ℝ) : ∃ b : Tangent n,u ∈ I →
      ‖b‖ ≤ calibratedRadius/2 ∧ fderiv ℝ (referenceSourceHamiltonian n j β α V T u) b=0 ∧
        IsMinOn (referenceSourceHamiltonian n j β α V T u) K b := by
    by_cases hu : u ∈ I
    · obtain ⟨b,_hb,hb2,hstat,hmin⟩ := exists_source_center p hp hβ hα4 hα8 hu.1 hu.2 n j V hV T
      refine ⟨b,fun _ => ⟨?_,hstat,hmin⟩⟩
      exact (pi_norm_le_iff_of_nonneg (div_nonneg calibratedRadius_pos.le (by norm_num : (0:ℝ) ≤ 2))).mpr hb2
    · exact ⟨0,fun h => False.elim (hu h)⟩
  choose b hb using hex
  have hbn (u : ℝ) (hu : u ∈ I) : ‖b u‖ ≤ calibratedRadius :=
    (hb u hu).1.trans (div_le_self calibratedRadius_pos.le (by norm_num : (1:ℝ) ≤ 2))
  have hmem (u : ℝ) (hu : u ∈ I) : b u ∈ K := by
    simpa only [K,Metric.mem_closedBall,dist_zero_right] using hbn u hu
  have hC : 0 ≤ (4*referenceFirstBudget)*(T.card : ℝ)/centerGap := by positivity [centerGap_pos,referenceFirstBudget_pos]
  have hLip : LipschitzOnWith ⟨(4*referenceFirstBudget)*(T.card : ℝ)/centerGap,hC⟩ b I := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    have hh := source_centers_lipschitz n j hα4 hα8 hp hβ1 hlarge hv.1 hv.2 V hV T
      (b v) (b u) (hbn v hv) (hbn u hu) (hb v hv).2.1 (hb u hu).2.1
    change dist (b u) (b v) ≤ ((4*referenceFirstBudget)*(T.card : ℝ)/centerGap)*dist u v
    simpa only [dist_eq_norm,Real.norm_eq_abs] using hh
  have hbc : ContinuousOn b I := hLip.continuousOn
  let H := hamiltonian n β α V
  let E (X : Tangent n) := β*referenceEnergy n j V T X
  let M (u : ℝ) := referenceSourceHamiltonian n j β α V T u (b u)
  let f (u : ℝ) := Real.log (chartPartition n j β α V T u)+M u
  let d (u : ℝ) := β*((∫ X : Tangent n,referenceEnergy n j V T X
    ∂((volume.restrict K).tilted (fun X => -referenceSourceHamiltonian n j β α V T u X)))-referenceEnergy n j V T (b u))
  have hEc : ContinuousOn (fun u => E (b u)) I :=
    (continuous_const.mul (contDiff_energy n j V T).continuous).comp_continuousOn hbc
  have hMd (u : ℝ) (hu : u ∈ I) : HasDerivWithinAt M (-E (b u)) I u := by
    have hh := Mettapedia.Analysis.ParametricMinimum.hasDerivWithinAt_minimum H E K b I u hu hmem
      (fun v hv => by
        have he : (fun z => H z-v*E z)=referenceSourceHamiltonian n j β α V T v := by
          funext z
          unfold H E referenceSourceHamiltonian referenceEnergy
          ring
        rw [he]
        exact (hb v hv).2.2)
      (hEc u hu)
    simpa only [M,H,E,referenceSourceHamiltonian,mul_assoc] using hh
  have hfd (u : ℝ) (hu : u ∈ I) : HasDerivWithinAt f (d u) I u := by
    have hh := (log_chartPartition_hasDerivAt n j β α V T u).hasDerivWithinAt.add (hMd u hu)
    change HasDerivWithinAt (fun v => Real.log (chartPartition n j β α V T v)+M v) (d u) I u
    have he : d u=(β*∫ X : Tangent n,referenceEnergy n j V T X
        ∂((volume.restrict K).tilted (fun X => -referenceSourceHamiltonian n j β α V T u X)))+(-E (b u)) := by
      dsimp only [d,E]
      ring
    rw [he]
    exact hh
  have hdb (u : ℝ) (hu : u ∈ I) : |d u| ≤ referenceMeanBudget*(T.card : ℝ) := by
    have hh := source_reference_mean_le n j hα4 hα8 hp hβ1 hlarge hu.1 hu.2 V hV T
      (b u) (hb u hu).1 (hb u hu).2.1 T
    simpa only [d,referenceEnergy,abs_mul,abs_of_pos hβ0] using hh
  have hfc : ContinuousOn f I := fun u hu => (hfd u hu).continuousWithinAt
  have hAt (u : ℝ) (hu : u ∈ interior I) : HasDerivAt f (d u) u :=
    (hfd u (interior_subset hu)).hasDerivAt (mem_interior_iff_mem_nhds.mp hu)
  have hzero : (0:ℝ) ∈ I := ⟨le_rfl,WilsonKineticResponse.sourceRate_pos.le⟩
  have hsigma : σ ∈ I := ⟨hσ0,hσ⟩
  have hup := (convex_Icc (0:ℝ) WilsonKineticResponse.sourceRate).image_sub_le_mul_sub_of_deriv_le hfc
    (fun u hu => (hAt u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => by rw [(hAt u hu).deriv];exact (abs_le.mp (hdb u (interior_subset hu))).2)
    0 hzero σ hsigma hσ0
  have hdown := (convex_Icc (0:ℝ) WilsonKineticResponse.sourceRate).image_sub_le_mul_sub_of_deriv_le
    (C := referenceMeanBudget*(T.card : ℝ)) hfc.neg
    (fun u hu => (hAt u hu).neg.differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [(hAt u hu).neg.deriv]
      have hh := (abs_le.mp (hdb u (interior_subset hu))).1
      linarith only [hh])
    0 hzero σ hsigma hσ0
  have hm0 := chartMinimum_eq n j β α V T 0 (b 0) (hmem 0 hzero) (hb 0 hzero).2.2
  have hmσ := chartMinimum_eq n j β α V T σ (b σ) (hmem σ hsigma) (hb σ hsigma).2.2
  have he : Real.log (chartPartition n j β α V T σ)-Real.log (chartPartition n j β α V T 0)-
      (chartMinimum n j β α V T 0-chartMinimum n j β α V T σ)=f σ-f 0 := by
    rw [hm0,hmσ]
    dsimp only [f,M]
    ring
  rw [he]
  simp only [Pi.neg_apply,sub_zero] at hup hdown
  apply abs_le.mpr
  constructor <;> nlinarith only [hup,hdown]


/-- One fixed entropy constant for the frozen positive-reference source. -/
def conditionalReferenceEntropyBudget : ℝ := referenceMeanBudget*WilsonKineticResponse.sourceRate
attribute [local irreducible] WilsonKineticResponse.sourceRate in
lemma conditionalReferenceEntropyBudget_pos : 0<conditionalReferenceEntropyBudget :=
  mul_pos referenceMeanBudget_pos WilsonKineticResponse.sourceRate_pos

/-- The actual normalized primitive chart law obeys the fixed-reference
source comparison after retaining the exact change of minimum. Constants
and the coupling threshold precede volume, reference depth and background.
Generated remainders, source-complement activities and cancellation of
this minimum shift against retained interactions are separate inputs. -/
theorem calibrated_chart_reference_source_entropy (p : ℝ) (hp : 0≤p) {β α : ℝ}
    (hβ : sourceCenterThreshold p≤β) (hα4 : 4≤α) (hα8 : α≤8)
    (n j : ℕ) (V : Field n)
    (hV : ∀ q : Plaquette 4 n,‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖≤p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    |Real.log (chartPartition n j β α V T WilsonKineticResponse.sourceRate)-
      Real.log (chartPartition n j β α V T 0)-
      (chartMinimum n j β α V T 0-chartMinimum n j β α V T WilsonKineticResponse.sourceRate)|≤
      conditionalReferenceEntropyBudget*(T.card:ℝ) :=
  abs_log_partition_add_minimum_sub_le p hp hβ hα4 hα8 WilsonKineticResponse.sourceRate_pos.le
    le_rfl n j V hV T

end Mettapedia.QuantumTheory.YangMills.WilsonConditionalReferenceEntropy
