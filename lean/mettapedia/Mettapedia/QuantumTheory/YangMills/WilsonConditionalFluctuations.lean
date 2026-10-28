import Mettapedia.ProbabilityTheory.CompactGibbsLocalization
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalCenter

/-!
# Normalized local fluctuations of the Wilson conditional chart

The actual conditional Hamiltonian includes the normalized averaged SU(2)
kernel and the logarithmic Haar Jacobian. Around its actual stationary
minimum, selected root-coordinate fluctuations have a positive quadratic
exponential moment with entropy proportional to the number of selected
roots. Constants precede volume and retained fields.

The domain is the declared regular product chart. These are centered
coordinate sources, not the physical curvature sources of a full generated
measure. The source minimum shift and the sourced chart-complement ledger
are separate obligations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512
noncomputable section
open Finset Set MeasureTheory
open scoped Classical Topology ContDiff

namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalFluctuations
open Mettapedia.ProbabilityTheory CompactGibbsLocalization
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonCoordinates SU2WilsonAveragedRooted
open SU2WilsonAveragedBlock SU2WilsonBlockPilot
open SU2WilsonAveragedFixedRoot WilsonConditionalKinetic WilsonConditionalCenter

def fluctuationRate : ℝ := centerGap / 8
def fluctuationEntropy : ℝ := 36 * centerWeightMass / centerGap
def boundaryScoreBudget : ℝ := 6*centerWeightMass/calibratedRadius

lemma fluctuationRate_pos : 0 < fluctuationRate := div_pos centerGap_pos (by norm_num)
lemma fluctuationEntropy_pos : 0 < fluctuationEntropy :=
  div_pos (mul_pos (by norm_num) centerWeightMass_pos) centerGap_pos
lemma boundaryScoreBudget_pos : 0 < boundaryScoreBudget :=
  div_pos (mul_pos (by norm_num) centerWeightMass_pos) calibratedRadius_pos

lemma calibratedRadius_lt_smoothRadius : calibratedRadius < 1/66 := by
  have hp : 4 ≤ Real.pi^2 := by nlinarith only [Real.two_le_pi]
  have hk : kineticRate 4 ≤ 1 := by
    unfold kineticRate
    apply (div_le_iff₀ (by positivity : 0 < Real.pi^2*(65536+32/(4:ℝ)))).mpr
    norm_num at *
    nlinarith only [hp]
  calc
    calibratedRadius ≤ kineticRate 4/(36*16777216) := min_le_right _ _
    _ ≤ 1/(36*16777216) := div_le_div_of_nonneg_right hk (by norm_num)
    _ < 1/66 := by norm_num

lemma chart_probability (n : ℕ) (β α : ℝ) (V : Field n) :
    IsProbabilityMeasure ((volume.restrict (Metric.closedBall (0 : Tangent n) calibratedRadius)).tilted
      (fun A => -hamiltonian n β α V A)) := by
  rw [LogConcave.volume_restrict_closedBall_eq_ball _ calibratedRadius_pos.ne']
  apply LogConcave.ball_tilted_probability _ calibratedRadius_pos
  intro A hA
  apply (contDiffAt_hamiltonian n β α V A calibratedRadius_pos.le (min_le_left _ _)
    (fun i => (norm_le_pi_norm A i).trans ?_)).continuousAt.continuousWithinAt
  simpa only [Metric.mem_closedBall,dist_zero_right] using hA

lemma chart_partition_pos (n : ℕ) (β α : ℝ) (V : Field n) :
    0 < ∫ A in Metric.closedBall (0 : Tangent n) calibratedRadius,
      Real.exp (-hamiltonian n β α V A) := by
  have := chart_probability n β α V
  exact LogConcave.integral_exp_pos_of_tilted_probability _ (fun A => -hamiltonian n β α V A)

lemma chart_displacement_integrable (n : ℕ) (β α : ℝ) (V : Field n) (b : Tangent n) :
    Integrable (fun X : Tangent n => X-b)
      ((volume.restrict (Metric.closedBall (0 : Tangent n) calibratedRadius)).tilted
        (fun X => -hamiltonian n β α V X)) := by
  let μ := (volume.restrict (Metric.closedBall (0 : Tangent n) calibratedRadius)).tilted
    (fun X => -hamiltonian n β α V X)
  have : IsProbabilityMeasure μ := chart_probability n β α V
  have hc : Continuous (fun X : Tangent n => X-b) := continuous_id.sub continuous_const
  apply (integrable_const (calibratedRadius+‖b‖) : Integrable
    (fun _ : Tangent n => calibratedRadius+‖b‖) μ).mono' hc.aestronglyMeasurable
  apply (tilted_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with X hX
  have hx : ‖X‖ ≤ calibratedRadius := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hX
  exact (norm_sub_le X b).trans (add_le_add hx le_rfl)

lemma chart_score_integrable (n : ℕ) (β α : ℝ) (V : Field n) (C : Tangent n) :
    IntegrableOn (fun A => fderiv ℝ (hamiltonian n β α V) A C*
      Real.exp (-hamiltonian n β α V A)) (Metric.closedBall 0 calibratedRadius) := by
  let K := Metric.closedBall (0 : Tangent n) calibratedRadius
  have hc (A : Tangent n) (hA : A ∈ K) : ContDiffAt ℝ 2 (hamiltonian n β α V) A :=
    contDiffAt_hamiltonian n β α V A calibratedRadius_pos.le (min_le_left _ _)
      (fun i => (norm_le_pi_norm A i).trans
        (by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hA))
  have hH : ContinuousOn (hamiltonian n β α V) K :=
    fun A hA => (hc A hA).continuousAt.continuousWithinAt
  have hs : ContinuousOn (fun A => fderiv ℝ (hamiltonian n β α V) A C) K := by
    intro A hA
    have hd := ((hc A hA).fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).continuousAt
    exact (hd.clm_apply continuousAt_const).continuousWithinAt
  exact (hs.mul hH.neg.rexp).integrableOn_compact (isCompact_closedBall _ _)

lemma centered_radial_nonneg (n : ℕ) {α β p : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (b A : Tangent n) (hb : ‖b‖ ≤ calibratedRadius) (hA : ‖A‖ ≤ calibratedRadius)
    (hstation : fderiv ℝ (hamiltonian n β α V) b = 0) (o : RootIndex n) :
    0 ≤ fderiv ℝ (hamiltonian n β α V) A
      (LocalConvexity.scale (fun i => (weight n o i)^2) (A-b)) := by
  have hseg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖b+t • (A-b)‖ ≤ calibratedRadius := LogConcave.norm_affine_segment_le hb hA ht
  have hh := LocalConvexity.weighted_gradient_lower_from (hamiltonian n β α V)
    (weight n o) b (A-b)
    (fun t ht => contDiffAt_hamiltonian n β α V (b+t • (A-b)) calibratedRadius_pos.le
      (min_le_left _ _) (fun i => (norm_le_pi_norm _ i).trans (hseg t ht)))
    (fun t ht => hamiltonian_weighted_hessian n hα4 hα8 hp hβ hlarge V
      (b+t • (A-b)) (A-b) (fun i => (norm_le_pi_norm _ i).trans (hseg t ht)) hV o)
  simp only [add_sub_cancel,hstation,_root_.zero_apply,sub_zero] at hh
  exact (mul_nonneg (div_nonneg (mul_nonneg (by linarith only [hβ]) centerGap_pos.le) (by norm_num))
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).trans hh

/-- The expected directional score is bounded independently of volume and
coupling. Its boundary contribution is controlled by two inward centers. -/
theorem normalized_score_le (n : ℕ) {α β p : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (b : Tangent n) (hb : ‖b‖ ≤ calibratedRadius/2)
    (hstation : fderiv ℝ (hamiltonian n β α V) b = 0) (C : Tangent n) :
    |∫ A in Metric.closedBall 0 calibratedRadius,
      fderiv ℝ (hamiltonian n β α V) A C*Real.exp (-hamiltonian n β α V A)| /
      (∫ A in Metric.closedBall 0 calibratedRadius,Real.exp (-hamiltonian n β α V A)) ≤
        boundaryScoreBudget*(∑ i : RootIndex n,‖C i‖) := by
  have hH (A : Tangent n) (hA : ‖A‖ < (1/66:ℝ)) :
      ContDiffAt ℝ 1 (hamiltonian n β α V) A :=
    (contDiffAt_hamiltonian n β α V A (by norm_num : (0:ℝ) ≤ 1/66) le_rfl
      (fun i => (norm_le_pi_norm A i).trans hA.le)).of_le (by norm_num)
  have hs (o i : RootIndex n) : 0 ≤ weight n o i := (Real.exp_pos _).le
  have hs1 (o i : RootIndex n) : weight n o i ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr centerRate_pos.le) dist_nonneg)
  have hh := block_normalized_score_le calibratedRadius_pos calibratedRadius_lt_smoothRadius
    (hamiltonian n β α V) hH b hb (weight n) hs hs1
    (fun o => by simp only [weight,dist_self,mul_zero,Real.exp_zero]) (centerWeight_mass_le n)
    (fun o A hA => centered_radial_nonneg n hα4 hα8 hp hβ hlarge V hV b A
      (hb.trans (by linarith only [calibratedRadius_pos])) hA hstation o)
    (chart_partition_pos n β α V) C
  norm_num only [Fintype.card_fin] at hh
  simpa only [boundaryScoreBudget] using hh

/-- The single-root specialization uses the same actual chart center and
normalization, with no zero-flux assumption at the finite boundary. -/
theorem normalized_score_le_at_center (n : ℕ) {α β p : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (b : Tangent n) (hb : ‖b‖ ≤ calibratedRadius/2)
    (hstation : fderiv ℝ (hamiltonian n β α V) b = 0)
    (o : RootIndex n) (u : Vector) (hu : ‖u‖ ≤ 1) :
    |∫ A in Metric.closedBall 0 calibratedRadius,
        fderiv ℝ (hamiltonian n β α V) A (Pi.single o u)*Real.exp (-hamiltonian n β α V A)| /
      (∫ A in Metric.closedBall 0 calibratedRadius,Real.exp (-hamiltonian n β α V A)) ≤
        boundaryScoreBudget := by
  have hh := normalized_score_le n hα4 hα8 hp hβ hlarge V hV b hb hstation (Pi.single o u)
  have he : (∑ i : RootIndex n,‖(Pi.single o u : Tangent n) i‖)=‖u‖ := by
    have hp (i : RootIndex n) : ‖(Pi.single o u : Tangent n) i‖ = if i=o then ‖u‖ else 0 := by
      by_cases hi : i=o <;> simp [hi]
    simp only [hp,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [he] at hh
  exact hh.trans (mul_le_of_le_one_right boundaryScoreBudget_pos.le hu)

/-- At the explicit center threshold, the actual regular-chart conditional
law has local centered quadratic sources. The positive rate and entropy
constant are independent of the volume, retained field and parameter `p`.
The threshold may depend on `p`.
-/
theorem exists_centered_quadratic_sources (p : ℝ) (hp : 0 ≤ p) {β α : ℝ}
    (hβ : centerThreshold p ≤ β) (hα4 : 4 ≤ α) (hα8 : α ≤ 8)
    (n : ℕ) (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i))) - 1‖ ≤ p / Real.sqrt β) :
    ∃ b : Tangent n,
      (∀ i, ‖b i‖ ≤ centerConstant * (p / Real.sqrt β)) ∧
      (∀ i, ‖b i‖ ≤ calibratedRadius/2) ∧
      fderiv ℝ (hamiltonian n β α V) b = 0 ∧
      IsMinOn (hamiltonian n β α V) (Metric.closedBall 0 calibratedRadius) b ∧
      ∀ (T : Finset (RootIndex n)) (ε : ℝ), 0 ≤ ε → ε ≤ fluctuationRate →
        Real.log (∫ A in Metric.closedBall 0 calibratedRadius,
          Real.exp (-hamiltonian n β α V A + (ε*β) * ∑ i ∈ T, ‖A i-b i‖^2)) -
        Real.log (∫ A in Metric.closedBall 0 calibratedRadius,
          Real.exp (-hamiltonian n β α V A)) ≤
          fluctuationEntropy * ε * (T.card : ℝ) := by
  obtain ⟨b,hb,hb2,hstat,hmin⟩ := exists_interior_center p hp hβ hα4 hα8 n V hV
  refine ⟨b,hb,hb2,hstat,hmin,?_⟩
  intro T ε hε hεrate
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have hβ0 : 0 < β := by linarith only [hβ1]
  have hlarge : thermalThreshold 4 p ≤ β :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hbnorm : ‖b‖ ≤ calibratedRadius :=
    (pi_norm_le_iff_of_nonneg calibratedRadius_pos.le).mpr
      (fun i => (hb2 i).trans (by linarith only [calibratedRadius_pos]))
  have hH (A : Tangent n) (hA : ‖A‖ < (1/66 : ℝ)) :
      ContDiffAt ℝ 2 (hamiltonian n β α V) A :=
    contDiffAt_hamiltonian n β α V A (by norm_num : (0:ℝ) ≤ 1/66) le_rfl
      (fun i => (norm_le_pi_norm A i).trans hA.le)
  have hs (o i : RootIndex n) : 0 ≤ weight n o i := (Real.exp_pos _).le
  have hs1 (o i : RootIndex n) : weight n o i ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr centerRate_pos.le) dist_nonneg
  have hu : ε*β ≤ (β*centerGap/2)/4 := by
    have h := mul_le_mul_of_nonneg_right hεrate hβ0.le
    dsimp only [fluctuationRate] at h
    nlinarith only [h]
  have h := block_log_source_le calibratedRadius_pos calibratedRadius_lt_smoothRadius
    (hamiltonian n β α V) hH b hbnorm hstat (weight n) hs hs1
    (fun o => by simp only [weight,dist_self,mul_zero,Real.exp_zero])
    (div_pos (mul_pos hβ0 centerGap_pos) (by norm_num)) (centerWeight_mass_le n)
    (fun o A hA v => hamiltonian_weighted_hessian n hα4 hα8 hp hβ1 hlarge V A v
      (fun i => (norm_le_pi_norm A i).trans hA) hV o)
    T (mul_nonneg hε hβ0.le) hu
  norm_num only [Fintype.card_fin] at h
  convert! h using 1
  unfold fluctuationEntropy
  field_simp [hβ0.ne',centerGap_pos.ne']
  ring

/-- The quadratic source estimate also gives selected local second moments
under the same actual chart normalization. -/
theorem exists_centered_second_moments (p : ℝ) (hp : 0 ≤ p) {β α : ℝ}
    (hβ : centerThreshold p ≤ β) (hα4 : 4 ≤ α) (hα8 : α ≤ 8)
    (n : ℕ) (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β) :
    ∃ b : Tangent n,
      (∀ i, ‖b i‖ ≤ centerConstant*(p/Real.sqrt β)) ∧
      (∀ i, ‖b i‖ ≤ calibratedRadius/2) ∧
      fderiv ℝ (hamiltonian n β α V) b = 0 ∧
      IsMinOn (hamiltonian n β α V) (Metric.closedBall 0 calibratedRadius) b ∧
      ∀ T : Finset (RootIndex n),
        (∫ A in Metric.closedBall 0 calibratedRadius,
          (∑ i ∈ T,‖A i-b i‖^2)*Real.exp (-hamiltonian n β α V A)) /
        (∫ A in Metric.closedBall 0 calibratedRadius,Real.exp (-hamiltonian n β α V A)) ≤
          fluctuationEntropy * (T.card : ℝ) / β := by
  obtain ⟨b,hb,hb2,hstat,hmin⟩ := exists_interior_center p hp hβ hα4 hα8 n V hV
  refine ⟨b,hb,hb2,hstat,hmin,?_⟩
  intro T
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hβ1
  have hlarge : thermalThreshold 4 p ≤ β :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hbn : ‖b‖ ≤ calibratedRadius := (pi_norm_le_iff_of_nonneg calibratedRadius_pos.le).mpr
    (fun i => (hb2 i).trans (div_le_self calibratedRadius_pos.le (by norm_num : (1:ℝ) ≤ 2)))
  have hH (A : Tangent n) (hA : ‖A‖ < (1/66:ℝ)) :
      ContDiffAt ℝ 2 (hamiltonian n β α V) A :=
    contDiffAt_hamiltonian n β α V A (by norm_num : (0:ℝ) ≤ 1/66) le_rfl
      (fun i => (norm_le_pi_norm A i).trans hA.le)
  have hs (o i : RootIndex n) : 0 ≤ weight n o i := (Real.exp_pos _).le
  have hs1 (o i : RootIndex n) : weight n o i ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr centerRate_pos.le) dist_nonneg)
  have hh := block_second_moment_le calibratedRadius_pos calibratedRadius_lt_smoothRadius
    (hamiltonian n β α V) hH b hbn hstat (weight n) hs hs1
    (fun o => by simp only [weight,dist_self,mul_zero,Real.exp_zero])
    (div_pos (mul_pos hβ0 centerGap_pos) (by norm_num)) (centerWeight_mass_le n)
    (fun o A hA v => hamiltonian_weighted_hessian n hα4 hα8 hp hβ1 hlarge V A v
      (fun i => (norm_le_pi_norm A i).trans hA) hV o) T
  norm_num only [Fintype.card_fin] at hh
  convert! hh using 1
  unfold fluctuationEntropy
  field_simp [hβ0.ne',centerGap_pos.ne']
  ring

end Mettapedia.QuantumTheory.YangMills.WilsonConditionalFluctuations
