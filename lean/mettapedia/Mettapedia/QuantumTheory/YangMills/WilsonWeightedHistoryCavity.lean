/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonWeightedHistoryHessian
import Mettapedia.ProbabilityTheory.CompactGibbsForcing

/-!
# Weighted moments in regular Wilson regions

The exact tilted regional kernel is determined by its interacting collar.
Logarithmic transport and the weighted Hessian bound give a one-root moment
with a spatially weighted force at the chosen comparison field.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open Finset Set MeasureTheory
open scoped Classical ContDiff Quaternion Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonWeightedHistoryCavity

open StrongCouplingCrossing (Plaquette linkAt holonomy exponentialVolumeBound)
open SU2WilsonAveragedBlock (Field)
open SU2WilsonAveragedRootedHistory (NoiseIndex NoiseConfig)
open SU2WilsonAveragedHaarHistory (HistoryTangent)
open SU2WilsonAveragedRegional (regionLaw regionLaw_collar regionLaw_smallHaar_eq collar)
open SU2WilsonAveragedPressure (noiseMultiplicity)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonBlockIntegration (potential)
open SU2WilsonCoordinates (Vector expChart quaternion smallHaar continuous_expChart)
open SU2WilsonAveragedSmallFieldHessian (fixedLogHamiltonian)
open SU2WilsonAveragedSmallFieldVariance (contDiffAt_logHamiltonian exp_freeze
  frozenLogSmallFieldLaw measurePreserving_frozenLogSmallFieldLaw)
open WilsonHistoryLocalConfinement (curvedRegularRadius curvedRegularRadius_pos
  curvedHessianRate curvedHessianRate_pos)
open WilsonGeneratedRegionalTail (centeredChartPotential contDiff_centeredChartPotential)
open WilsonWeightedHistoryHessian (tiltedLogHamiltonian tiltedLogHamiltonian_weighted_gap
  rootWeight rootWeight_pos rootWeight_le_one rootWeight_self weightRate sum_rootWeight_sq_le)
open Mettapedia.ProbabilityTheory.LocalConvexity (mass scale)
open Mettapedia.ProbabilityTheory.LogConcave (freezeCoordinates freezeCoordinates_apply
  insertCoordinates insertCoordinates_apply contDiff_freezeCoordinates norm_freezeCoordinates_le
  sum_norm_sq_insertCoordinates hessian_comp_affine_apply_on_open volume_restrict_closedBall_eq_ball
  memLp_tilted_compact)
open Mettapedia.ProbabilityTheory.ConditionalMoments
open Mettapedia.ProbabilityTheory.CompactGibbsForcing (block_coordinate_second_moment_with_force_at)

variable {n j : ℕ}

/-- The actual source on a regional integration with its exterior held fixed. -/
def regionCenteredPotential (T : Finset (NoiseIndex n j)) (b : HistoryTangent n j)
    (S : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j) (u : S → SU2) : ℝ :=
  ∑ i ∈ T, potential (Function.updateFinset ξ S u i * (expChart (b i))⁻¹)

private theorem continuous_regionCenteredPotential (T : Finset (NoiseIndex n j))
    (b : HistoryTangent n j) (S : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j) :
    Continuous (regionCenteredPotential T b S ξ) := by
  unfold regionCenteredPotential
  apply continuous_finsetSum
  intro i _
  exact potential.continuous.comp (((continuous_apply i).comp
    (WilsonPinnedIntegral.continuous_updateFinset ξ S)).mul continuous_const)

/-- The regional Wilson law tilted by the complete centered source. -/
def tiltedRegionLaw (β α t : ℝ) (ν : Measure SU2) (V : Field n)
    (T : Finset (NoiseIndex n j)) (b : HistoryTangent n j)
    (S : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j) : Measure (S → SU2) :=
  (regionLaw n j β α ν V S ξ).tilted (fun u => β*t*regionCenteredPotential T b S ξ u)

theorem tiltedRegionLaw_collar (β α t : ℝ) (ν : Measure SU2) (V : Field n)
    (T : Finset (NoiseIndex n j)) (b : HistoryTangent n j)
    (S : Finset (NoiseIndex n j)) (ξ ζ : NoiseConfig n j)
    (hξζ : ∀ i ∈ collar n j S, i ∉ S → ξ i = ζ i) :
    tiltedRegionLaw β α t ν V T b S ξ = tiltedRegionLaw β α t ν V T b S ζ := by
  let c := ∑ i ∈ T.filter (fun i => i ∉ S),
    (potential (ξ i * (expChart (b i))⁻¹) - potential (ζ i * (expChart (b i))⁻¹))
  have h (u : S → SU2) : regionCenteredPotential T b S ξ u - regionCenteredPotential T b S ζ u = c := by
    rw [regionCenteredPotential, regionCenteredPotential, ← sum_sub_distrib]
    dsimp only [c]
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> simp [Function.updateFinset, hi]
  have he : (fun u => β*t*regionCenteredPotential T b S ξ u) =
      (fun u => β*t*regionCenteredPotential T b S ζ u + β*t*c) := by
    funext u
    linarith only [congrArg (fun x => β*t*x) (h u)]
  rw [tiltedRegionLaw, tiltedRegionLaw, regionLaw_collar n j β α ν V S ξ ζ hξζ, he, tilted_add_const]

/-- Log cost of the tilted region with its exact Haar Jacobian. -/
def frozenTiltedLogHamiltonian (β α t : ℝ) (V : Field n) (T : Finset (NoiseIndex n j))
    (b : HistoryTangent n j) (S : Finset (NoiseIndex n j)) (ξ : HistoryTangent n j)
    (A : S → Vector) : ℝ :=
  tiltedLogHamiltonian n j β α t V T b (freezeCoordinates S ξ A)

private theorem contDiffAt_tiltedLogHamiltonian (β α t : ℝ) (V : Field n)
    (T : Finset (NoiseIndex n j)) (b B : HistoryTangent n j)
    (hB : ‖B‖ ≤ (1/66:ℝ)) :
    ContDiffAt ℝ 2 (tiltedLogHamiltonian n j β α t V T b) B :=
  (contDiffAt_logHamiltonian n j β α V B (by norm_num : 0 ≤ (1/66:ℝ)) le_rfl
    (fun i => (norm_le_pi_norm B i).trans hB)).sub
    ((((contDiff_centeredChartPotential T b).of_le (by simp)).contDiffAt :
      ContDiffAt ℝ 2 (centeredChartPotential T b) B).const_smul (β*t))

theorem measurePreserving_frozenTiltedLaw (β α t : ℝ) (V : Field n)
    (T : Finset (NoiseIndex n j)) (b : HistoryTangent n j)
    (S : Finset (NoiseIndex n j)) (ξ : HistoryTangent n j)
    {r : ℝ} (hr : 0 < r) (hr' : r < (1/66:ℝ)) (hξ : ∀ i ∉ S, ‖ξ i‖ ≤ (1/66:ℝ)) :
    MeasurePreserving (fun (A : S → Vector) i => expChart (A i))
      ((volume.restrict (Metric.closedBall 0 r)).tilted
        (fun A => -frozenTiltedLogHamiltonian β α t V T b S ξ A))
      (tiltedRegionLaw β α t (smallHaar r) V T b S (fun i => expChart (ξ i))) := by
  have hrπ : r ≤ Real.pi := hr'.le.trans (by linarith [Real.two_le_pi])
  have h := measurePreserving_frozenLogSmallFieldLaw n j β α V hr hrπ S ξ
    (fun i hi => (hξ i hi).trans_lt (by linarith [Real.two_le_pi]))
  let F (A : S → Vector) := -fixedLogHamiltonian n j β α V (freezeCoordinates S ξ A)
  let Q (u : S → SU2) := β*t*regionCenteredPotential T b S (fun i => expChart (ξ i)) u
  have hQ : Continuous Q := (continuous_regionCenteredPotential T b S _).const_mul _
  have hm := measurePreserving_tilted_measurable h Q hQ.measurable
  have hF : ContinuousOn F (Metric.closedBall 0 r) := by
    intro A hA
    have hn : ‖A‖ ≤ (1/66:ℝ) :=
      (show ‖A‖ ≤ r by simpa only [Metric.mem_closedBall, dist_zero_right] using hA).trans hr'.le
    have ha := norm_freezeCoordinates_le S ξ A (by norm_num : 0 ≤ (1/66:ℝ)) hn hξ
    have hh := contDiffAt_logHamiltonian n j β α V (freezeCoordinates S ξ A)
      (by norm_num : 0 ≤ (1/66:ℝ)) le_rfl (fun i => (norm_le_pi_norm _ i).trans ha)
    exact (hh.comp A (contDiff_freezeCoordinates S ξ).contDiffAt).continuousAt.neg.continuousWithinAt
  have hi : Integrable (fun A => Real.exp (F A))
      ((volume : Measure (S → Vector)).restrict (Metric.ball 0 r)) :=
    (hF.rexp.integrableOn_compact (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
  rw [frozenLogSmallFieldLaw, tilted_tilted hi, ← volume_restrict_closedBall_eq_ball _ hr.ne'] at hm
  have hE : (fun A => -frozenTiltedLogHamiltonian β α t V T b S ξ A) =
      F + Q ∘ (fun (A : S → Vector) i => expChart (A i)) := by
    funext A
    have hx := exp_freeze n j S ξ A
    have he : Q (fun i => expChart (A i)) = β*t*centeredChartPotential T b (freezeCoordinates S ξ A) := by
      unfold Q regionCenteredPotential centeredChartPotential
      rw [← hx]
      rfl
    change -frozenTiltedLogHamiltonian β α t V T b S ξ A = F A + Q (fun i => expChart (A i))
    rw [he]
    change -(fixedLogHamiltonian n j β α V (freezeCoordinates S ξ A) -
      β*t*centeredChartPotential T b (freezeCoordinates S ξ A)) = _
    dsimp only [F]
    ring
  rw [tiltedRegionLaw, regionLaw_smallHaar_eq, hE]
  exact hm

private theorem insert_scale (S : Finset (NoiseIndex n j)) (w : NoiseIndex n j → ℝ) (A : S → Vector) :
    insertCoordinates S (scale (fun i : S => w i) A) = scale w (insertCoordinates S A) := by
  funext i
  by_cases hi : i ∈ S <;> simp [scale, insertCoordinates_apply, hi]

private theorem logLaw_root_moment_le {α β t r : ℝ} (hα : 0 < α) (hα8 : α ≤ 8)
    (hβ : 1 ≤ β) (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate α j ≤ β)
    (V : Field n)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤
      curvedHessianRate α j/1728)
    (ht : 0 ≤ t) (ht' : t ≤ curvedHessianRate α j/(8*Real.exp (curvedRegularRadius α j)))
    (hr : 0 < r) (hr' : r ≤ curvedRegularRadius α j)
    (T : Finset (NoiseIndex n j)) (b : HistoryTangent n j)
    (S : Finset (NoiseIndex n j)) (z : HistoryTangent n j)
    (hz : ∀ i ∉ S, ‖z i‖ ≤ curvedRegularRadius α j)
    (hb : ‖(fun i : S => b i)‖ ≤ r) (o : S) (f : S → ℝ)
    (hforce : ∀ A : S → Vector,
      |fderiv ℝ (frozenTiltedLogHamiltonian β α t V T b S z) (fun i : S => b i)
        (scale (fun i : S => (rootWeight α n j o i)^2) A)| ≤
        ∑ i : S, (rootWeight α n j o i)^2*f i*‖A i‖) :
    let κ := β*curvedHessianRate α j/8
    (∫ A : S → Vector, ‖A o - b o‖^2 ∂((volume.restrict (Metric.closedBall 0 r)).tilted
        (fun A => -frozenTiltedLogHamiltonian β α t V T b S z A))) ≤
      (6/κ)*((noiseMultiplicity j:ℝ)*exponentialVolumeBound 4 (2*weightRate α j)) +
        (∑ i : S, (rootWeight α n j o i)^2*(f i)^2)/κ^2 := by
  intro κ
  let w (i : S) := rootWeight α n j o i
  let z₀ (i : S) := b i
  let G := tiltedLogHamiltonian n j β α t V T b
  let H := frozenTiltedLogHamiltonian β α t V T b S z
  have hκ : 0 < κ := div_pos (mul_pos (by linarith) (curvedHessianRate_pos hα j)) (by norm_num)
  have hR : curvedRegularRadius α j < (1/66:ℝ) :=
    (min_le_left (1/128:ℝ) _).trans_lt (by norm_num)
  have hn (A : S → Vector) (hA : ‖A‖ ≤ (1/66:ℝ)) :
      ‖freezeCoordinates S z A‖ ≤ (1/66:ℝ) :=
    norm_freezeCoordinates_le S z A (by norm_num) hA (fun i hi => (hz i hi).trans hR.le)
  have hH (A : S → Vector) (hA : ‖A‖ < (1/66:ℝ)) : ContDiffAt ℝ 2 H A :=
    (contDiffAt_tiltedLogHamiltonian β α t V T b _ (hn A hA.le)).comp A
      (contDiff_freezeCoordinates S z).contDiffAt
  have hGap (B : S → Vector) (hB : ‖B‖ ≤ r) (A : S → Vector) :
      κ*mass (scale w A) ≤ fderiv ℝ (fderiv ℝ H) B A (scale (fun i => (w i)^2) A) := by
    have hBfull := norm_freezeCoordinates_le S z B (curvedRegularRadius_pos hα j).le
      (hB.trans hr') hz
    have hG : ContDiffOn ℝ 2 G (Metric.ball 0 (1/66:ℝ)) := by
      intro B hB
      exact (contDiffAt_tiltedLogHamiltonian β α t V T b B
        (by simpa only [Metric.mem_ball, dist_zero_right] using
          (show dist B 0 ≤ (1/66:ℝ) from (Metric.mem_ball.mp hB).le))).contDiffWithinAt
    change κ*mass (scale w A) ≤ fderiv ℝ
      (fderiv ℝ (fun x => G (insertCoordinates S x + (fun i => if i ∈ S then 0 else z i))))
        B A (scale (fun i => (w i)^2) A)
    rw [hessian_comp_affine_apply_on_open G (insertCoordinates S) _ Metric.isOpen_ball hG,
      insert_scale S (fun i => (rootWeight α n j o i)^2)]
    · have hm : mass (scale w A) =
          mass (scale (rootWeight α n j o) (insertCoordinates S A)) := by
        rw [← insert_scale S (rootWeight α n j o)]
        exact (sum_norm_sq_insertCoordinates S (scale w A)).symm
      rw [hm]
      exact tiltedLogHamiltonian_weighted_gap hα hα8 n j hβ hthermal V _ _
        (fun i => (norm_le_pi_norm _ i).trans hBfull) hV o T b ht ht'
    · simpa only [Metric.mem_ball, dist_zero_right, freezeCoordinates] using hBfull.trans_lt hR
  have hmoment := block_coordinate_second_moment_with_force_at hr (hr'.trans_lt hR) hκ H hH z₀ hb w f
    (fun i => (rootWeight_pos α n j o i).le) (fun i => rootWeight_le_one hα n j o i)
    o (rootWeight_self α n j o) hGap hforce
  have hw : ∑ i : S, (w i)^2 ≤ (noiseMultiplicity j:ℝ)*exponentialVolumeBound 4 (2*weightRate α j) := by
    rw [Finset.sum_coe_sort S (fun i => (rootWeight α n j o i)^2)]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => sq_nonneg _)).trans
      (sum_rootWeight_sq_le hα n j o)
  have h₀ : ((2:ℝ)*(Fintype.card (Fin 3):ℝ)/κ) = 6/κ := by norm_num
  rw [h₀] at hmoment
  exact hmoment.trans (add_le_add_left (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 6/κ)) _)

private theorem groupMark_integral_le {ι : Type*} [Fintype ι] (o : ι) (b : Vector) (r : ℝ)
    (H : (ι → Vector) → ℝ) {ν : Measure (ι → SU2)}
    (hm : MeasurePreserving (fun (A : ι → Vector) i => expChart (A i))
      ((volume.restrict (Metric.closedBall 0 r)).tilted (fun A => -H A)) ν) :
    (∫ u, potential (u o * (expChart b)⁻¹) ∂ν) ≤
      (1/2:ℝ)*∫ A, ‖A o-b‖^2 ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun A => -H A)) := by
  have hg : Continuous (fun u : ι → SU2 => potential (u o * (expChart b)⁻¹)) :=
    potential.continuous.comp ((continuous_apply o).mul continuous_const)
  rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hg.measurable.aestronglyMeasurable,
    ← integral_const_mul]
  have hK := isCompact_closedBall (0 : ι → Vector) r
  apply integral_mono
    ((memLp_tilted_compact volume (fun A => -H A)
      (fun A : ι → Vector => potential (expChart (A o) * (expChart b)⁻¹))
      (potential.continuous.comp ((continuous_expChart.comp (continuous_apply o)).mul continuous_const))
      hK 1).integrable le_rfl)
    ((memLp_tilted_compact volume (fun A => -H A) (fun A : ι → Vector => (1/2:ℝ)*‖A o-b‖^2)
      (by fun_prop) hK 1).integrable le_rfl)
  intro A
  have hchord := WilsonRegionalSourceErasure.chordDistance_sq (expChart (A o)) (expChart b)
  have hn := WilsonCycleResponse.expChart_chord_global (A o) b
  have hs : WilsonRegionalMinimum.chordDistance (expChart (A o)) (expChart b)^2 ≤ ‖A o-b‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [hchord] at hs
  linarith only [hs]

/-- The exact chart-Haar tilted regional law has a one-root centered
moment bound. Only its interacting exterior collar is required to be in
the chart. The remaining force is that of this very law at the center. -/
theorem tiltedRegionLaw_root_moment_le {α β t r : ℝ} (hα : 0 < α) (hα8 : α ≤ 8)
    (hβ : 1 ≤ β) (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate α j ≤ β)
    (V : Field n)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤
      curvedHessianRate α j/1728)
    (ht : 0 ≤ t) (ht' : t ≤ curvedHessianRate α j/(8*Real.exp (curvedRegularRadius α j)))
    (hr : 0 < r) (hr' : r ≤ curvedRegularRadius α j)
    (T : Finset (NoiseIndex n j)) (b : HistoryTangent n j)
    (S : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j) (z : HistoryTangent n j)
    (hz : ∀ i ∉ S, ‖z i‖ ≤ curvedRegularRadius α j)
    (hξ : ∀ i ∈ collar n j S, i ∉ S → ξ i = expChart (z i))
    (hb : ‖(fun i : S => b i)‖ ≤ r) (o : S) (f : S → ℝ)
    (hforce : ∀ A : S → Vector,
      |fderiv ℝ (frozenTiltedLogHamiltonian β α t V T b S z) (fun i : S => b i)
        (scale (fun i : S => (rootWeight α n j o i)^2) A)| ≤
        ∑ i : S, (rootWeight α n j o i)^2*f i*‖A i‖) :
    let κ := β*curvedHessianRate α j/8
    (∫ u, potential (u o * (expChart (b o))⁻¹)
        ∂tiltedRegionLaw β α t (smallHaar r) V T b S ξ) ≤
      (3/κ)*((noiseMultiplicity j:ℝ)*exponentialVolumeBound 4 (2*weightRate α j)) +
        (∑ i : S, (rootWeight α n j o i)^2*(f i)^2)/(2*κ^2) := by
  intro κ
  have hR : curvedRegularRadius α j < (1/66:ℝ) :=
    (min_le_left (1/128:ℝ) _).trans_lt (by norm_num)
  rw [tiltedRegionLaw_collar β α t (smallHaar r) V T b S ξ _ hξ]
  have hm := measurePreserving_frozenTiltedLaw β α t V T b S z hr (hr'.trans_lt hR)
    (fun i hi => (hz i hi).trans hR.le)
  refine (groupMark_integral_le o (b o) r _ hm).trans ?_
  have hbnd := logLaw_root_moment_le hα hα8 hβ hthermal V hV ht ht' hr hr' T b S z hz hb o f hforce
  exact (mul_le_mul_of_nonneg_left hbnd (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by
    let M := (noiseMultiplicity j:ℝ)*exponentialVolumeBound 4 (2*weightRate α j)
    let F := ∑ i : S, (rootWeight α n j o i)^2*(f i)^2
    change (1/2:ℝ)*(6/κ*M + F/κ^2) = 3/κ*M + F/(2*κ^2)
    ring)

end Mettapedia.QuantumTheory.YangMills.WilsonWeightedHistoryCavity
