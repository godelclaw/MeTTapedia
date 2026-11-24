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
open SU2WilsonAveragedResolvent (origin)
open SU2WilsonAveragedEntropyLocality (sum_exp_origins)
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
  rootWeight rootWeight_pos rootWeight_le_one rootWeight_self weightRate weightRate_pos
  sum_rootWeight_sq_le rowBudget rowBudget_pos entryMajorant entryMajorant_nonneg
  entryMajorant_column_le fixedLogHamiltonian_spike_force_difference_le
  fixedLogHamiltonian_spike_force_eq_of_local_agreement curvedRegularRadius_le)
open Mettapedia.ProbabilityTheory.LocalConvexity (mass scale localWeight)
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

theorem frozenTiltedLogHamiltonian_zero (β α : ℝ) (V : Field n) (T : Finset (NoiseIndex n j))
    (b : HistoryTangent n j) (S : Finset (NoiseIndex n j)) (z : HistoryTangent n j) :
    frozenTiltedLogHamiltonian β α 0 V T b S z =
      fixedLogHamiltonian n j β α V ∘ freezeCoordinates S z := by
  funext X
  simp only [frozenTiltedLogHamiltonian, tiltedLogHamiltonian, mul_zero, zero_smul, sub_zero,
    Function.comp_apply]

private theorem contDiffAt_tiltedLogHamiltonian (β α t : ℝ) (V : Field n)
    (T : Finset (NoiseIndex n j)) (b B : HistoryTangent n j)
    (hB : ‖B‖ ≤ (1/66:ℝ)) :
    ContDiffAt ℝ 2 (tiltedLogHamiltonian n j β α t V T b) B :=
  (contDiffAt_logHamiltonian n j β α V B (by norm_num : 0 ≤ (1/66:ℝ)) le_rfl
    (fun i => (norm_le_pi_norm B i).trans hB)).sub
    ((((contDiff_centeredChartPotential T b).of_le (by simp)).contDiffAt :
      ContDiffAt ℝ 2 (centeredChartPotential T b) B).const_smul (β*t))

theorem contDiffAt_frozenTiltedLogHamiltonian (β α t : ℝ) (V : Field n)
    (T : Finset (NoiseIndex n j)) (b : HistoryTangent n j)
    (S : Finset (NoiseIndex n j)) (z : HistoryTangent n j) (X : S → Vector)
    (hX : ‖X‖ ≤ (1/66:ℝ)) (hz : ∀ i ∉ S, ‖z i‖ ≤ (1/66:ℝ)) :
    ContDiffAt ℝ 2 (frozenTiltedLogHamiltonian β α t V T b S z) X :=
  (contDiffAt_tiltedLogHamiltonian β α t V T b _
    (norm_freezeCoordinates_le S z X (by norm_num) hX hz)).comp X
    (contDiff_freezeCoordinates S z).contDiffAt

theorem fderiv_comp_freezeCoordinates_apply (S : Finset (NoiseIndex n j)) (z : HistoryTangent n j)
    (H : HistoryTangent n j → ℝ) (X A : S → Vector)
    (hH : DifferentiableAt ℝ H (freezeCoordinates S z X)) :
    fderiv ℝ (H ∘ freezeCoordinates S z) X A =
      fderiv ℝ H (freezeCoordinates S z X) (insertCoordinates S A) := by
  have hs : HasFDerivAt (freezeCoordinates S z) (insertCoordinates S) X :=
    ((insertCoordinates S).hasFDerivAt (x := X)).add_const _
  exact congrArg (fun L : (S → Vector) →L[ℝ] ℝ => L A)
    (hH.hasFDerivAt.comp X hs).fderiv

theorem insertCoordinates_single (S : Finset (NoiseIndex n j)) (i : S) (u : Vector) :
    insertCoordinates S (Pi.single i u) = Pi.single (i : NoiseIndex n j) u := by
  funext k
  by_cases he : k = (i : NoiseIndex n j)
  · subst k
    simp only [insertCoordinates_apply, dite_eq_left i.property, Subtype.coe_eta, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne he, insertCoordinates_apply]
    split_ifs with hk
    · have hk' : (⟨k,hk⟩ : S) ≠ i := fun h => he (congrArg Subtype.val h)
      simp only [Pi.single_eq_of_ne hk']
    · rfl

/-- Sum the separate force bounds on the unfrozen coordinate directions. -/
theorem abs_apply_insertCoordinates_le (S : Finset (NoiseIndex n j))
    (L : HistoryTangent n j →L[ℝ] ℝ) (A : S → Vector) (f : S → ℝ)
    (hL : ∀ i : S, ∀ u, |L (Pi.single (i : NoiseIndex n j) u)| ≤ f i*‖u‖) :
    |L (insertCoordinates S A)| ≤ ∑ i : S, f i*‖A i‖ := by
  have h := congrArg (fun a : S → Vector => L (insertCoordinates S a))
    (Finset.univ_sum_single A).symm
  simp only [map_sum, insertCoordinates_single] at h
  rw [h]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => hL i (A i)))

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

theorem sum_restricted_rootWeight_sq_le {α : ℝ} (hα : 0 < α) (S : Finset (NoiseIndex n j))
    (o : NoiseIndex n j) :
    ∑ i : S, (rootWeight α n j o i)^2 ≤
      (noiseMultiplicity j:ℝ)*exponentialVolumeBound 4 (2*weightRate α j) := by
  rw [Finset.sum_coe_sort S (fun i => (rootWeight α n j o i)^2)]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => sq_nonneg _)).trans
    (sum_rootWeight_sq_le hα n j o)

/-- Freezing the exterior preserves the weighted gap of the actual
tilted log Hamiltonian on the remaining coordinate directions. -/
theorem frozenTiltedLogHamiltonian_weighted_gap {α β t : ℝ}
    (hα : 0 < α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate α j ≤ β)
    (V : Field n)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤
      curvedHessianRate α j/1728)
    (T : Finset (NoiseIndex n j)) (b : HistoryTangent n j)
    (S : Finset (NoiseIndex n j)) (z : HistoryTangent n j)
    (hz : ∀ i ∉ S, ‖z i‖ ≤ curvedRegularRadius α j)
    (ht : 0 ≤ t) (ht' : t ≤ curvedHessianRate α j/(8*Real.exp (curvedRegularRadius α j)))
    (o : NoiseIndex n j) (B A : S → Vector) (hB : ‖B‖ ≤ curvedRegularRadius α j) :
    let w (i : S) := rootWeight α n j o i
    (β*curvedHessianRate α j/8)*mass (scale w A) ≤
      fderiv ℝ (fderiv ℝ (frozenTiltedLogHamiltonian β α t V T b S z)) B A
        (scale (fun i => (w i)^2) A) := by
  intro w
  let G := tiltedLogHamiltonian n j β α t V T b
  have hR : curvedRegularRadius α j < (1/66:ℝ) :=
    (min_le_left (1/128:ℝ) _).trans_lt (by norm_num)
  have hBfull := norm_freezeCoordinates_le S z B (curvedRegularRadius_pos hα j).le
    hB hz
  have hG : ContDiffOn ℝ 2 G (Metric.ball 0 (1/66:ℝ)) := by
    intro B hB
    exact (contDiffAt_tiltedLogHamiltonian β α t V T b B
      (by simpa only [Metric.mem_ball, dist_zero_right] using
        (show dist B 0 ≤ (1/66:ℝ) from (Metric.mem_ball.mp hB).le))).contDiffWithinAt
  change (β*curvedHessianRate α j/8)*mass (scale w A) ≤ fderiv ℝ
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
  let H := frozenTiltedLogHamiltonian β α t V T b S z
  have hκ : 0 < κ := div_pos (mul_pos (by linarith) (curvedHessianRate_pos hα j)) (by norm_num)
  have hR : curvedRegularRadius α j < (1/66:ℝ) :=
    (min_le_left (1/128:ℝ) _).trans_lt (by norm_num)
  have hH (A : S → Vector) (hA : ‖A‖ < (1/66:ℝ)) : ContDiffAt ℝ 2 H A :=
    contDiffAt_frozenTiltedLogHamiltonian β α t V T b S z A hA.le
      (fun i hi => (hz i hi).trans hR.le)
  have hGap (B : S → Vector) (hB : ‖B‖ ≤ r) (A : S → Vector) :
      κ*mass (scale w A) ≤ fderiv ℝ (fderiv ℝ H) B A (scale (fun i => (w i)^2) A) :=
    frozenTiltedLogHamiltonian_weighted_gap hα hα8 hβ hthermal V hV T b S z hz ht ht'
      o B A (hB.trans hr')
  have hmoment := block_coordinate_second_moment_with_force_at hr (hr'.trans_lt hR) hκ H hH z₀ hb w f
    (fun i => (rootWeight_pos α n j o i).le) (fun i => rootWeight_le_one hα n j o i)
    o (rootWeight_self α n j o) hGap hforce
  have hw := sum_restricted_rootWeight_sq_le hα S (o : NoiseIndex n j)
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

/-- The centered tilt contributes zero first derivative in the free
directions at the comparison field, for any frozen exterior. -/
theorem frozenTiltedLogHamiltonian_force_eq (β α t : ℝ) (V : Field n)
    (T : Finset (NoiseIndex n j)) (b : HistoryTangent n j)
    (S : Finset (NoiseIndex n j)) (z : HistoryTangent n j) (A : S → Vector)
    (hb : ∀ i ∈ S, ‖b i‖ ≤ (1/66:ℝ)) (hz : ∀ i ∉ S, ‖z i‖ ≤ (1/66:ℝ)) :
    fderiv ℝ (frozenTiltedLogHamiltonian β α t V T b S z) (fun i : S => b i) A =
      fderiv ℝ (fixedLogHamiltonian n j β α V)
        (freezeCoordinates S z (fun i : S => b i)) (insertCoordinates S A) := by
  let X (i : S) := b i
  let F := freezeCoordinates S z
  let H := fixedLogHamiltonian n j β α V
  let Q := centeredChartPotential T b ∘ F
  have hQ : IsLocalMin Q X := Filter.Eventually.of_forall (fun Y => by
    change centeredChartPotential T b (F X) ≤ centeredChartPotential T b (F Y)
    unfold centeredChartPotential
    apply sum_le_sum
    intro i _
    by_cases hi : i ∈ S
    · change potential (expChart (F X i)*(expChart (b i))⁻¹) ≤
        potential (expChart (F Y i)*(expChart (b i))⁻¹)
      rw [show F X i = b i by simp only [F, freezeCoordinates_apply, dite_eq_left hi, X],
        mul_inv_cancel, SU2WilsonAssembly.Periodic.potential_one]
      exact (SU2WilsonBlockIntegration.potential_bounds _).1
    · have he : F X i = F Y i := by simp only [F, freezeCoordinates_apply, dite_eq_right hi]
      rw [he])
  have hZ : fderiv ℝ Q X = 0 := hQ.fderiv_eq_zero
  have hDiff : DifferentiableAt ℝ H (F X) := by
    apply (contDiffAt_logHamiltonian n j β α V (F X) (by norm_num : 0 ≤ (1/66:ℝ))
      le_rfl ?_).differentiableAt (by norm_num)
    intro i
    dsimp only [F]
    rw [freezeCoordinates_apply]
    split_ifs with hi
    · exact hb i hi
    · exact hz i hi
  have hF : DifferentiableAt ℝ F X :=
    ((contDiff_freezeCoordinates S z (k := 1)).differentiable (by simp)).differentiableAt
  have hQdiff : DifferentiableAt ℝ Q X :=
    ((contDiff_centeredChartPotential T b).differentiable (by simp)).differentiableAt.comp X hF
  change fderiv ℝ (H ∘ F - (β*t) • Q) X A = _
  rw [fderiv_sub (hDiff.comp X hF) (hQdiff.const_smul _), fderiv_const_smul hQdiff, hZ,
    smul_zero, sub_zero]
  exact fderiv_comp_freezeCoordinates_apply S z H X A hDiff

private def boundaryForce (n j : ℕ) (α β R : ℝ) (o i : NoiseIndex n j) : ℝ :=
  if R-4 ≤ dist (origin n j o) (origin n j i)
  then 2*β*curvedRegularRadius α j*rowBudget else 0

private theorem frozenTiltedLogHamiltonian_boundary_force_le {α β : ℝ} (hα : 0 < α)
    (hα8 : α ≤ 8) (hβ : 1 ≤ β) (t R : ℝ) (V : Field n)
    (T : Finset (NoiseIndex n j)) (b : HistoryTangent n j)
    (S : Finset (NoiseIndex n j)) (z : HistoryTangent n j) (o : S)
    (hb : ∀ i, ‖b i‖ ≤ curvedRegularRadius α j)
    (hz : ∀ i ∉ S, ‖z i‖ ≤ curvedRegularRadius α j)
    (hnear : ∀ i ∉ S, dist (origin n j o) (origin n j i) < R → z i = b i)
    (hstat : ∀ i ∈ S, ∀ u, fderiv ℝ (fixedLogHamiltonian n j β α V) b (Pi.single i u) = 0)
    (A : S → Vector) :
    |fderiv ℝ (frozenTiltedLogHamiltonian β α t V T b S z) (fun i : S => b i) A| ≤
      ∑ i : S, boundaryForce n j α β R o i*‖A i‖ := by
  let ρ := curvedRegularRadius α j
  let H := fixedLogHamiltonian n j β α V
  let C := freezeCoordinates S z (fun i : S => b i)
  have hρ := curvedRegularRadius_pos hα j
  have hρ' := curvedRegularRadius_le α j
  have hβ0 : 0 ≤ β := by linarith
  have hC (i : NoiseIndex n j) : ‖C i‖ ≤ ρ := by
    dsimp only [C]
    rw [freezeCoordinates_apply]
    split_ifs
    · exact hb i
    · exact hz i ‹_›
  rw [frozenTiltedLogHamiltonian_force_eq β α t V T b S z A
    (fun i _ => (hb i).trans hρ') (fun i hi => (hz i hi).trans hρ')]
  change |fderiv ℝ H C (insertCoordinates S A)| ≤ _
  apply abs_apply_insertCoordinates_le S (fderiv ℝ H C) A
  intro i u
  by_cases hi : R-4 ≤ dist (origin n j o) (origin n j i)
  · have hd := fixedLogHamiltonian_spike_force_difference_le n j hα.le hα8 hβ V b C
      (fun k => (hb k).trans hρ') (fun k => (hC k).trans hρ') i u
    rw [hstat i i.property u, sub_zero] at hd
    have hwidth (k : NoiseIndex n j) : ‖C k-b k‖ ≤ 2*ρ :=
      (norm_sub_le _ _).trans (by linarith only [hC k, hb k])
    have hsum : (∑ k, entryMajorant n j k i*‖C k-b k‖) ≤ rowBudget*(2*ρ) := by
      calc
        _ ≤ ∑ k, entryMajorant n j k i*(2*ρ) := sum_le_sum (fun k _ =>
          mul_le_mul_of_nonneg_left (hwidth k) (entryMajorant_nonneg n j k i))
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (entryMajorant_column_le n j i) (by positivity)
    exact hd.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hβ0)
      (norm_nonneg _)).trans_eq (by simp only [boundaryForce, ite_eq_left hi, ρ]; ring))
  · have he (k : NoiseIndex n j) (hk : dist (origin n j k) (origin n j i) ≤ 4) :
        C k = b k := by
      dsimp only [C]
      rw [freezeCoordinates_apply]
      split_ifs with hkS
      · rfl
      · apply hnear k hkS
        have htri := dist_triangle (origin n j o) (origin n j i) (origin n j k)
        rw [dist_comm (origin n j i) (origin n j k)] at htri
        linarith only [htri, hk, lt_of_not_ge hi]
    rw [fixedLogHamiltonian_spike_force_eq_of_local_agreement n j hα.le hα8 hβ V b C
      (fun k => (hb k).trans hρ') (fun k => (hC k).trans hρ') i u he,
      hstat i i.property u]
    simp only [boundaryForce, ite_eq_right hi, abs_zero, zero_mul, le_refl]

private theorem boundaryForce_weighted_sq_le {α : ℝ} (hα : 0 < α) (β R : ℝ)
    (S : Finset (NoiseIndex n j)) (o : S) :
    (∑ i : S, (rootWeight α n j o i)^2*(boundaryForce n j α β R o i)^2) ≤
      (2*β*curvedRegularRadius α j*rowBudget)^2*Real.exp (-(weightRate α j)*(R-4))*
        ((noiseMultiplicity j:ℝ)*exponentialVolumeBound 4 (weightRate α j)) := by
  let η := weightRate α j
  let a := 2*β*curvedRegularRadius α j*rowBudget
  let c := a^2*Real.exp (-η*(R-4))
  have hc : 0 ≤ c := mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  have hη := weightRate_pos hα j
  have h (i : S) : (rootWeight α n j o i)^2*(boundaryForce n j α β R o i)^2 ≤
      c*Real.exp (-η*dist (origin n j o) (origin n j i)) := by
    let d := dist (origin n j o) (origin n j i)
    by_cases hi : R-4 ≤ d
    · have hh : Real.exp (-η*d) ≤ Real.exp (-η*(R-4)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hi (neg_nonpos.mpr hη.le))
      have he : (rootWeight α n j o i)^2*(boundaryForce n j α β R o i)^2 =
          (a^2*Real.exp (-η*d))*Real.exp (-η*d) := by
        dsimp only [rootWeight, localWeight, boundaryForce]
        rw [ite_eq_left hi]
        change (Real.exp (-η*d))^2*a^2 = _
        ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (sq_nonneg _)) (Real.exp_nonneg _)
    · have hz : boundaryForce n j α β R o i = 0 := ite_eq_right hi
      rw [hz, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero]
      exact mul_nonneg hc (Real.exp_nonneg _)
  have hsum : (∑ i : S, Real.exp (-η*dist (origin n j o) (origin n j i))) ≤
      (noiseMultiplicity j:ℝ)*exponentialVolumeBound 4 η := by
    rw [Finset.sum_coe_sort S (fun i => Real.exp (-η*dist (origin n j o) (origin n j i)))]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => Real.exp_nonneg _)).trans
      (sum_exp_origins hη n j (origin n j o))
  calc
    _ ≤ ∑ i : S, c*Real.exp (-η*dist (origin n j o) (origin n j i)) :=
      sum_le_sum (fun i _ => h i)
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum hc

/-- The thermal term in the regional centered potential bound. -/
def cavityThermalBudget (α : ℝ) (j : ℕ) : ℝ :=
  24*((noiseMultiplicity j:ℝ)*exponentialVolumeBound 4 (2*weightRate α j))/
    curvedHessianRate α j

/-- The coefficient before the exterior force's spatial decay. -/
def cavityExteriorBudget (α : ℝ) (j : ℕ) : ℝ :=
  128*(curvedRegularRadius α j*rowBudget)^2*
    ((noiseMultiplicity j:ℝ)*exponentialVolumeBound 4 (weightRate α j))/
    (curvedHessianRate α j)^2

/-- Around a common stationary field, the actual tilted region has
the thermal fluctuation term and an exponentially suppressed force
from any exterior that agrees with that field inside radius `R`. -/
theorem tiltedRegionLaw_root_moment_le_of_exterior_agreement {α β t r : ℝ}
    (hα : 0 < α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate α j ≤ β)
    (V : Field n)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤
      curvedHessianRate α j/1728)
    (ht : 0 ≤ t) (ht' : t ≤ curvedHessianRate α j/(8*Real.exp (curvedRegularRadius α j)))
    (hr : 0 < r) (hr' : r ≤ curvedRegularRadius α j)
    (T : Finset (NoiseIndex n j)) (b : HistoryTangent n j)
    (S : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j) (z : HistoryTangent n j)
    (hz : ∀ i ∉ S, ‖z i‖ ≤ curvedRegularRadius α j)
    (hξ : ∀ i ∈ collar n j S, i ∉ S → ξ i = expChart (z i))
    (hb : ∀ i, ‖b i‖ ≤ r) (o : S) (R : ℝ)
    (hnear : ∀ i ∉ S, dist (origin n j o) (origin n j i) < R → z i = b i)
    (hstat : ∀ i ∈ S, ∀ u, fderiv ℝ (fixedLogHamiltonian n j β α V) b (Pi.single i u) = 0) :
    (∫ u, potential (u o * (expChart (b o))⁻¹)
        ∂tiltedRegionLaw β α t (smallHaar r) V T b S ξ) ≤
      cavityThermalBudget α j/β + cavityExteriorBudget α j*Real.exp (-(weightRate α j)*(R-4)) := by
  let κ := β*curvedHessianRate α j/8
  let η := weightRate α j
  have hβ0 : 0 < β := by linarith
  have hγ := curvedHessianRate_pos hα j
  have hcap : ‖(fun i : S => b i)‖ ≤ r := (pi_norm_le_iff_of_nonneg hr.le).mpr (fun i => hb i)
  have hforce (A : S → Vector) :=
    frozenTiltedLogHamiltonian_boundary_force_le hα hα8 hβ t R V T b S z o
      (fun i => (hb i).trans hr') hz hnear hstat (scale (fun i : S => (rootWeight α n j o i)^2) A)
  have hcavity := tiltedRegionLaw_root_moment_le hα hα8 hβ hthermal V hV ht ht' hr hr'
    T b S ξ z hz hξ hcap o (fun i => boundaryForce n j α β R o i) (fun A => by
      simpa only [scale, norm_smul, Real.norm_eq_abs, abs_pow, sq_abs, mul_assoc, mul_left_comm] using hforce A)
  refine hcavity.trans ((add_le_add_right (div_le_div_of_nonneg_right
    (boundaryForce_weighted_sq_le hα β R S o) (by positivity : 0 ≤ 2*κ^2)) _).trans_eq ?_)
  unfold cavityThermalBudget cavityExteriorBudget
  dsimp only [κ, η]
  field_simp [hβ0.ne', hγ.ne']; ring

/-- This choice makes the squared force cost have thermal order. -/
def logarithmicCavityRadius (α β : ℝ) (j : ℕ) : ℝ :=
  4+Real.log β/weightRate α j

theorem logarithmicCavityRadius_ge_four {α β : ℝ} (hα : 0 < α) (hβ : 1 ≤ β) (j : ℕ) :
    4 ≤ logarithmicCavityRadius α β j :=
  le_add_of_nonneg_right (div_nonneg (Real.log_nonneg hβ) (weightRate_pos hα j).le)

theorem cavity_bound_at_logarithmicRadius {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (j : ℕ) :
    cavityThermalBudget α j/β +
      cavityExteriorBudget α j*Real.exp (-(weightRate α j)*(logarithmicCavityRadius α β j-4)) =
      (cavityThermalBudget α j+cavityExteriorBudget α j)/β := by
  have hη := weightRate_pos hα j
  have he : -(weightRate α j)*(logarithmicCavityRadius α β j-4) = -Real.log β := by
    unfold logarithmicCavityRadius
    field_simp [hη.ne']; ring
  rw [he, Real.exp_neg, Real.exp_log hβ, add_div, div_eq_mul_inv (cavityExteriorBudget α j)]

end Mettapedia.QuantumTheory.YangMills.WilsonWeightedHistoryCavity
