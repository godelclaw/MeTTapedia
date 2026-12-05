/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonWeightedHistoryCavity
import Mettapedia.QuantumTheory.YangMills.WilsonCurvedHistoryHessian
import Mettapedia.QuantumTheory.YangMills.WilsonCoherentHistory

/-!
# Stationary centers of regular Wilson histories with pins

At aligned root logs, the exact normalized kernel and logarithmic Haar
terms are stationary. The finest Wilson action supplies the remaining
force. A volume-independent bound on this force, including changes due
to pins, locates a free-coordinate minimum in the interior of the chart.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Finset Set Filter
open scoped Classical ContDiff Quaternion Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonWeightedHistoryCenter

open StrongCouplingCrossing (Plaquette linkAt holonomy exponentialVolumeBound)
open WilsonDyadicGeometry (doubleIndex scaleIndex blockIndexEquiv)
open SU2WilsonAveragedBlock (Field)
open SU2WilsonAveragedRooted (RootIndex Tangent contDiff_action_rootedChart rootedChart)
open SU2WilsonAveragedRegional (fineSupport mem_rootSupport)
open SU2WilsonAveragedRootedHistory (NoiseIndex historyRootMap)
open SU2WilsonAveragedHaarHistory (HistoryTangent contDiff_action_components finest_action_one)
open SU2WilsonAveragedLaplace (finestField historyCost historyCost_bounds
  historyPenalty historyPenalty_nonneg historyAction)
open SU2WilsonCoordinates (Vector quaternion haarPotential haarPotential_minimum)
open SU2WilsonAveragedFixedRoot (fixedChart fixedChart_zero referenceFamily contDiff_finest_fixedChart)
open SU2WilsonAveragedSmallFieldHessian (fixedLogHamiltonian fixedChartCost rootedAmplitude)
open SU2WilsonAveragedSmallFieldVariance (contDiffAt_logHamiltonian)
open SU2WilsonBlockIntegration (potential)
open SU2WilsonAssembly.ScaleTwo (totalAction)
open WilsonCurrentScoreForcing (finest_fixedChart_top topL)
open WilsonCurvedHistoryHessian (referenceFamily_chord)
open WilsonCoherentHistory (coherent_cost)
open WilsonHistoryLocalConfinement (curvedHessianRate curvedHessianRate_pos
  curvedRegularRadius curvedRegularRadius_pos)
open WilsonWeightedHistoryHessian (rootWeight weightRate weightRate_pos rootWeight_pos rootWeight_self
  rootWeight_le_one sum_rootWeight_sq_le curvedRegularRadius_le rowBudget rowBudget_pos entryMajorant
  entryMajorant_nonneg entryMajorant_column_le fixedLogHamiltonian_spike_force_difference_le
  fixedLogHamiltonian_weighted_curved_gap_at_on_support)
open WilsonWeightedHistoryCavity (frozenTiltedLogHamiltonian
  frozenTiltedLogHamiltonian_zero contDiffAt_frozenTiltedLogHamiltonian fderiv_comp_freezeCoordinates_apply
  insertCoordinates_single abs_apply_insertCoordinates_le sum_restricted_rootWeight_sq_le)
open SU2WilsonAveragedResolvent (origin)
open SU2WilsonAveragedPressure (noiseMultiplicity noiseMultiplicity_pos)
open Mettapedia.ProbabilityTheory.LogConcave (freezeCoordinates freezeCoordinates_apply insertCoordinates
  insertCoordinates_apply norm_freezeCoordinates_le sum_norm_sq_insertCoordinates
  hessian_comp_affine_apply_on_open)
open Mettapedia.ProbabilityTheory.LocalConvexity (mass scale weighted_stationary_of_isMinOn_closedBall
  weighted_gradient_lower mass_le_of_weighted_stationary)

private def finestAction (n j : ℕ) (V : Field n) (A : HistoryTangent n j) : ℝ :=
  totalAction (scaleIndex n (j+1)) (finestField n j (fixedChart n j V A))

/-- Only the finest Wilson action contributes to the first variation
at the aligned logarithmic reference. -/
theorem fixedLogHamiltonian_zero_force_eq (n j : ℕ) {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (V : Field n) (A : HistoryTangent n j) :
    fderiv ℝ (fixedLogHamiltonian n j β α V) 0 A =
      β * fderiv ℝ (fun B : HistoryTangent n j =>
        totalAction (scaleIndex n (j+1)) (finestField n j (fixedChart n j V B))) 0 A := by
  let H := fixedLogHamiltonian n j β α V
  let F := finestAction n j V
  let K := H - β • F
  have hk0 : K 0 = ∑ _i : NoiseIndex n j, haarPotential 0 := by
    change historyCost n j β α (V, fixedChart n j V 0) +
      (∑ _i : NoiseIndex n j, haarPotential 0) -
        β * totalAction (scaleIndex n (j+1)) (finestField n j (fixedChart n j V 0)) = _
    rw [fixedChart_zero, coherent_cost, finest_action_one]
    simp only [mul_inv_cancel, SU2WilsonAssembly.Periodic.potential_one,
      sum_const_zero, mul_zero, add_zero, add_sub_cancel_left]
  have hK : IsLocalMin K 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : HistoryTangent n j) Real.pi_pos] with B hB
    change K 0 ≤ K B
    rw [hk0]
    have h0 := (historyCost_bounds n hβ hα j V (fixedChart n j V B)).1
    change β*(F B+α*historyPenalty n j (V,fixedChart n j V B)) ≤ _ at h0
    have hcost : β * F B ≤ fixedChartCost n j β α V B :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (mul_nonneg hα (historyPenalty_nonneg n j (V,fixedChart n j V B)))) hβ).trans h0
    have hhaar : (∑ _i : NoiseIndex n j, haarPotential 0) ≤ ∑ i, haarPotential (B i) := by
      apply sum_le_sum
      intro i _
      exact haarPotential_minimum ((norm_le_pi_norm B i).trans_lt
        (by simpa only [Metric.mem_ball,dist_zero_right] using hB))
    change _ ≤ fixedChartCost n j β α V B + (∑ i, haarPotential (B i)) - β * F B
    linarith only [hcost, hhaar]
  have hH : DifferentiableAt ℝ H 0 :=
    (contDiffAt_logHamiltonian n j β α V 0 (by norm_num : (0:ℝ) ≤ 0)
      (by norm_num : (0:ℝ) ≤ 1/66) (by simp)).differentiableAt (by norm_num)
  have hF : DifferentiableAt ℝ F 0 :=
    ((contDiff_action_components (fun B => finestField n j (fixedChart n j V B))
      (contDiff_finest_fixedChart n j V)).differentiable (by simp)).differentiableAt
  have hD : HasFDerivAt K (fderiv ℝ H 0 - β • fderiv ℝ F 0) 0 :=
    hH.hasFDerivAt.sub (hF.hasFDerivAt.const_smul β)
  have he := congrArg (fun L : HistoryTangent n j →L[ℝ] ℝ => L A)
    (hK.hasFDerivAt_eq_zero hD)
  change fderiv ℝ H 0 A = β*fderiv ℝ F 0 A
  simpa only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul,
    _root_.zero_apply, sub_eq_zero] using he

private theorem mem_rootSupport_of_active_amplitude (n : ℕ) (A : Tangent n)
    (e : StrongCouplingCrossing.Link 4 (doubleIndex n))
    (he : rootedAmplitude n (fun k => 3 * ‖A k‖) e ≠ 0) :
    ∃ k, k ∈ SU2WilsonAveragedRegional.rootSupport n e ∧ A k ≠ 0 := by
  obtain ⟨e, rfl⟩ := (blockIndexEquiv 4 n).surjective e
  rw [rootedAmplitude, Equiv.symm_apply_apply] at he
  rcases e with (l | l) | l
  · exact (he rfl).elim
  · exact ⟨.inl l, (mem_rootSupport _ _ _).mpr rfl, fun h => he (by simp [h])⟩
  · by_cases h : WilsonBlockGauge.IsTree l.val
    · exact (he (by simp [h])).elim
    · exact ⟨.inr ⟨l,h⟩, (mem_rootSupport _ _ _).mpr rfl, fun hk => he (by simp [h,hk])⟩

/-- The aligned force charges only fine reference plaquettes reading a
root in `S`. Its per-root coefficient is independent of volume and depth. -/
theorem fixedLogHamiltonian_zero_force_le_on_support (n j : ℕ) {β α θ : ℝ}
    (hβ : 0 ≤ β) (hα : 0 ≤ α) (hθ : 0 ≤ θ) (V : Field n) (S : Finset (NoiseIndex n j))
    (hV : ∀ p : Plaquette 4 (scaleIndex n (j+1)), (∃ i ∈ S, i ∈ fineSupport n j p) →
      ‖quaternion (holonomy (fun i => referenceFamily n V (j+1) (linkAt p i))) - 1‖ ≤ θ)
    (A : HistoryTangent n j) (hA : ∀ i ∉ S, A i = 0) :
    |fderiv ℝ (fixedLogHamiltonian n j β α V) 0 A| ≤ 18*β*θ*∑ i, ‖A i‖ := by
  let U := referenceFamily n V j
  let F (u : Tangent (scaleIndex n j)) := totalAction (doubleIndex (scaleIndex n j))
    (rootedChart (scaleIndex n j) U u)
  have hF : DifferentiableAt ℝ F 0 :=
    ((contDiff_action_rootedChart (scaleIndex n j) U).differentiable (by simp)).differentiableAt
  have hF' : HasFDerivAt F (fderiv ℝ F 0) (topL n j 0) := by
    rw [map_zero]
    exact hF.hasFDerivAt
  have h := hF'.comp 0 (topL n j).hasFDerivAt
  rw [fixedLogHamiltonian_zero_force_eq n j hβ hα V A]
  simp_rw [finest_fixedChart_top]
  change |β * fderiv ℝ (F ∘ topL n j) 0 A| ≤ _
  rw [h.fderiv]
  simp only [abs_mul, abs_of_nonneg hβ, ContinuousLinearMap.comp_apply]
  have hforce := WilsonConditionalCenter.action_force_bound_of_active_chord (scaleIndex n j) U
    (θ := θ) (topL n j A) (by
      rintro p ⟨i,hi⟩
      obtain ⟨k,hk,hkn⟩ := mem_rootSupport_of_active_amplitude _ _ _ hi
      apply hV p
      have hlink : linkAt p i ∈ StrongCouplingCrossing.support p :=
        mem_image.mpr ⟨i,mem_univ _,rfl⟩
      cases j with
      | zero =>
        have hkS : k ∈ S := by by_contra h; exact hkn (hA k h)
        exact ⟨k,hkS,mem_biUnion.mpr ⟨_,hlink,hk⟩⟩
      | succ j =>
        have hkS : Sum.inr k ∈ S := by by_contra h; exact hkn (hA (.inr k) h)
        exact ⟨.inr k,hkS,mem_biUnion.mpr ⟨_,hlink,Finset.inr_mem_disjSum.mpr hk⟩⟩)
  have hm : (∑ i, ‖topL n j A i‖) ≤ ∑ i, ‖A i‖ := by
    cases j with
    | zero => exact le_rfl
    | succ j =>
      change (∑ i, ‖A (.inr i)‖) ≤ ∑ i, ‖A i‖
      calc
        _ ≤ (∑ i : NoiseIndex n j, ‖A (.inl i)‖) +
            (∑ i : RootIndex (scaleIndex n (j+1)), ‖A (.inr i)‖) :=
          le_add_of_nonneg_left (sum_nonneg (fun i _ => norm_nonneg (A (.inl i))))
        _ = _ := (Fintype.sum_sum_type (fun i : NoiseIndex n (j+1) => ‖A i‖)).symm
  calc
    _ ≤ β * (18*θ*∑ i, ‖topL n j A i‖) := mul_le_mul_of_nonneg_left hforce hβ
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hm (by positivity)) hβ).trans_eq (by ring)

/-- The aligned force under a common retained curvature threshold. -/
theorem fixedLogHamiltonian_zero_force_le (n j : ℕ) {β α θ : ℝ}
    (hβ : 0 ≤ β) (hα : 0 ≤ α) (hθ : 0 ≤ θ) (V : Field n)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤ θ)
    (A : HistoryTangent n j) :
    |fderiv ℝ (fixedLogHamiltonian n j β α V) 0 A| ≤ 18*β*θ*∑ i, ‖A i‖ :=
  fixedLogHamiltonian_zero_force_le_on_support n j hβ hα hθ V univ
    (fun p _ => referenceFamily_chord n V hθ hV (j+1) p) A (by simp)

/-- The exterior pins add their log size times the Hessian column bound
to the aligned force on the free region. Only the interacting fine
reference plaquettes are needed for the latter. -/
theorem pinnedLogHamiltonian_zero_force_le_on_support (n j : ℕ) {β α θV θP : ℝ}
    (hβ : 1 ≤ β) (hα : 0 ≤ α) (hα8 : α ≤ 8) (hθV : 0 ≤ θV)
    (hθP : 0 ≤ θP) (hθP' : θP ≤ (1/66:ℝ)) (V : Field n) (S : Finset (NoiseIndex n j))
    (hV : ∀ p : Plaquette 4 (scaleIndex n (j+1)), (∃ i ∈ S, i ∈ fineSupport n j p) →
      ‖quaternion (holonomy (fun i => referenceFamily n V (j+1) (linkAt p i))) - 1‖ ≤ θV)
    (z : HistoryTangent n j) (hz : ∀ i ∉ S, ‖z i‖ ≤ θP)
    (A : S → Vector) :
    |fderiv ℝ (fixedLogHamiltonian n j β α V ∘ freezeCoordinates S z) 0 A| ≤
      β*(18*θV+rowBudget*θP)*(∑ i : S, ‖A i‖) := by
  let P := freezeCoordinates S z (0 : S → Vector)
  let H := fixedLogHamiltonian n j β α V
  have hβ0 : 0 ≤ β := by linarith
  have hP (k : NoiseIndex n j) : ‖P k‖ ≤ θP := by
    rw [show P k = freezeCoordinates S z (0 : S → Vector) k from rfl, freezeCoordinates_apply]
    split_ifs with hk
    · simpa only [Pi.zero_apply, norm_zero] using hθP
    · exact hz k hk
  have hH : DifferentiableAt ℝ H P :=
    (contDiffAt_logHamiltonian n j β α V P hθP hθP' hP).differentiableAt (by norm_num)
  rw [fderiv_comp_freezeCoordinates_apply S z H 0 A hH, Finset.mul_sum]
  apply abs_apply_insertCoordinates_le S (fderiv ℝ H P) A (fun _ => β*(18*θV+rowBudget*θP))
  intro i u
  let I : HistoryTangent n j := Pi.single (i : NoiseIndex n j) u
  have hD := fixedLogHamiltonian_spike_force_difference_le n j hα hα8 hβ V 0 P
    (by simp) (fun k => (hP k).trans hθP') i u
  change |fderiv ℝ H P I-fderiv ℝ H 0 I| ≤
    β*(∑ k, entryMajorant n j k i*‖P k-(0 : HistoryTangent n j) k‖)*‖u‖ at hD
  simp only [Pi.zero_apply, sub_zero] at hD
  have hrow : (∑ k, entryMajorant n j k i*‖P k‖) ≤ rowBudget*θP := by
    calc
      _ ≤ ∑ k, entryMajorant n j k i*θP :=
        sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hP k) (entryMajorant_nonneg n j k i))
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (entryMajorant_column_le n j i) hθP
  have hI : (∑ k, ‖I k‖) = ‖u‖ := by
    rw [sum_eq_single (i : NoiseIndex n j)]
    · simp only [I, Pi.single_eq_same]
    · intro k _ hk
      simp only [I, Pi.single_eq_of_ne hk, norm_zero]
    · simp
  have hZ : |fderiv ℝ H 0 I| ≤ (18*β*θV)*‖u‖ := by
    rw [← hI]
    apply fixedLogHamiltonian_zero_force_le_on_support n j hβ0 hα hθV V S hV I
    intro k hk
    have hki : k ≠ (i : NoiseIndex n j) := by rintro rfl; exact hk i.property
    simp [I, Pi.single_eq_of_ne hki]
  calc
    |fderiv ℝ H P I| = |(fderiv ℝ H P I-fderiv ℝ H 0 I)+fderiv ℝ H 0 I| := by rw [sub_add_cancel]
    _ ≤ |fderiv ℝ H P I-fderiv ℝ H 0 I| + |fderiv ℝ H 0 I| := abs_add_le _ _
    _ ≤ β*(rowBudget*θP)*‖u‖ + (18*β*θV)*‖u‖ :=
      add_le_add (hD.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrow hβ0) (norm_nonneg _))) hZ
    _ = _ := by ring

/-- The pinned force under a common retained curvature threshold. -/
theorem pinnedLogHamiltonian_zero_force_le (n j : ℕ) {β α θV θP : ℝ}
    (hβ : 1 ≤ β) (hα : 0 ≤ α) (hα8 : α ≤ 8) (hθV : 0 ≤ θV)
    (hθP : 0 ≤ θP) (hθP' : θP ≤ (1/66:ℝ)) (V : Field n)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤ θV)
    (S : Finset (NoiseIndex n j)) (z : HistoryTangent n j) (hz : ∀ i ∉ S, ‖z i‖ ≤ θP)
    (A : S → Vector) :
    |fderiv ℝ (fixedLogHamiltonian n j β α V ∘ freezeCoordinates S z) 0 A| ≤
      β*(18*θV+rowBudget*θP)*(∑ i : S, ‖A i‖) :=
  pinnedLogHamiltonian_zero_force_le_on_support n j hβ hα hα8 hθV hθP hθP' V S
    (fun p _ => referenceFamily_chord n V hθV hV (j+1) p) z hz A

/-- The uniform displacement budget for the free coordinates of the
pinned chart minimum. The two chord and log scales are independent. -/
def centerDisplacementBound (α : ℝ) (j : ℕ) (θV θP : ℝ) : ℝ :=
  8*(18*θV+rowBudget*θP)*
    Real.sqrt ((noiseMultiplicity j:ℝ)*exponentialVolumeBound 4 (2*weightRate α j))/
    curvedHessianRate α j

private theorem frozenLogHamiltonian_weighted_gap_on_support (n j : ℕ) {α β θV : ℝ}
    (hα : 0 < α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate α j ≤ β)
    (hθV' : θV ≤ curvedHessianRate α j/1728) (V : Field n) (S : Finset (NoiseIndex n j))
    (hV : ∀ p : Plaquette 4 (scaleIndex n (j+1)), (∃ i ∈ S, i ∈ fineSupport n j p) →
      ‖quaternion (holonomy (fun i => referenceFamily n V (j+1) (linkAt p i))) - 1‖ ≤ θV)
    (z : HistoryTangent n j) (hz : ∀ i ∉ S, ‖z i‖ ≤ curvedRegularRadius α j)
    (o : S) (B A : S → Vector) (hB : ‖B‖ ≤ curvedRegularRadius α j) :
    let w (i : S) := rootWeight α n j o i
    (β*curvedHessianRate α j/8)*mass (scale w A) ≤
      fderiv ℝ (fderiv ℝ (fixedLogHamiltonian n j β α V ∘ freezeCoordinates S z)) B A
        (scale (fun i => (w i)^2) A) := by
  intro w
  let H := fixedLogHamiltonian n j β α V
  let s := rootWeight α n j o
  have hR : curvedRegularRadius α j < (1/66:ℝ) :=
    (min_le_left (1/128:ℝ) _).trans_lt (by norm_num)
  have hBfull := norm_freezeCoordinates_le S z B (curvedRegularRadius_pos hα j).le hB hz
  have hH : ContDiffOn ℝ 2 H (Metric.ball 0 (1/66:ℝ)) := by
    intro x hx
    have hnorm : ‖x‖ ≤ (1/66:ℝ) := by
      simpa only [Metric.mem_ball, dist_zero_right] using (Metric.mem_ball.mp hx).le
    exact (contDiffAt_logHamiltonian n j β α V x (by norm_num : (0:ℝ) ≤ 1/66)
      le_rfl (fun i => (norm_le_pi_norm x i).trans hnorm)).contDiffWithinAt
  have hinsert (W : NoiseIndex n j → ℝ) :
      insertCoordinates S (scale (fun i : S => W i) A) = scale W (insertCoordinates S A) := by
    funext i
    by_cases hi : i ∈ S <;> simp [scale, hi]
  have hm : mass (scale w A) = mass (scale s (insertCoordinates S A)) := by
    rw [← hinsert s]
    exact (sum_norm_sq_insertCoordinates S (scale w A)).symm
  change _ ≤ fderiv ℝ (fderiv ℝ (fun x => H (insertCoordinates S x +
    (fun i => if i ∈ S then 0 else z i)))) B A (scale (fun i => (w i)^2) A)
  rw [hessian_comp_affine_apply_on_open H (insertCoordinates S) _ Metric.isOpen_ball hH,
    hinsert (fun i => (s i)^2), hm]
  · have h := fixedLogHamiltonian_weighted_curved_gap_at_on_support hα hα8 n j hβ hthermal
      V S (freezeCoordinates S z B) (insertCoordinates S A)
      (fun i hi => by simp [hi]) (fun i => (norm_le_pi_norm _ i).trans hBfull)
      (fun p _ hp => (hV p hp).trans hθV') (origin n j o)
      (weightRate_pos hα j).le le_rfl
    have hg : 0 ≤ β*curvedHessianRate α j := by
      exact mul_nonneg (by linarith) (curvedHessianRate_pos hα j).le
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [hg])
      (sum_nonneg fun _ _ => sq_nonneg _)) h
  · simpa only [Metric.mem_ball, dist_zero_right, freezeCoordinates] using hBfull.trans_lt hR

/-- The pinned log-history cost has a stationary point inside the regular
cap when its interacting reference curvature and its held logs satisfy
the stated margin. Retained plaquettes outside the free region's
interaction supports do not enter the hypothesis. -/
theorem exists_pinned_stationary_center_on_support (n j : ℕ) {α β θV θP r : ℝ}
    (hα : 0 < α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate α j ≤ β)
    (hr : 0 < r) (hr' : r ≤ curvedRegularRadius α j)
    (hθV : 0 ≤ θV) (hθV' : θV ≤ curvedHessianRate α j/1728)
    (hθP : 0 ≤ θP) (hθP' : θP ≤ r)
    (hmargin : centerDisplacementBound α j θV θP ≤ r/2)
    (V : Field n) (S : Finset (NoiseIndex n j))
    (hV : ∀ p : Plaquette 4 (scaleIndex n (j+1)), (∃ i ∈ S, i ∈ fineSupport n j p) →
      ‖quaternion (holonomy (fun i => referenceFamily n V (j+1) (linkAt p i))) - 1‖ ≤ θV)
    (z : HistoryTangent n j) (hz : ∀ i ∉ S, ‖z i‖ ≤ θP) :
    let H := fixedLogHamiltonian n j β α V ∘ freezeCoordinates S z
    ∃ B : S → Vector, (∀ i, ‖B i‖ ≤ centerDisplacementBound α j θV θP) ∧
      IsMinOn H (Metric.closedBall 0 r) B ∧ fderiv ℝ H B = 0 := by
  intro H₀
  let H := frozenTiltedLogHamiltonian β α 0 V ∅ (0 : HistoryTangent n j) S z
  have hH₀ : H = H₀ := frozenTiltedLogHamiltonian_zero β α V ∅ 0 S z
  rw [← hH₀]
  let κ := β*curvedHessianRate α j/8
  let F := 18*θV+rowBudget*θP
  let M := (noiseMultiplicity j:ℝ)*exponentialVolumeBound 4 (2*weightRate α j)
  have hβ0 : 0 < β := by linarith
  have hγ := curvedHessianRate_pos hα j
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hF : 0 ≤ F := by dsimp only [F]; positivity [rowBudget_pos]
  have hrSmall : r ≤ (1/66:ℝ) := hr'.trans (curvedRegularRadius_le α j)
  have hreg (A : S → Vector) (hA : ‖A‖ ≤ r) : ContDiffAt ℝ 2 H A :=
    contDiffAt_frozenTiltedLogHamiltonian β α 0 V ∅ 0 S z A (hA.trans hrSmall)
      (fun i hi => (hz i hi).trans (hθP'.trans hrSmall))
  have ha (A : S → Vector) (hA : A ∈ Metric.closedBall 0 r) : ‖A‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hA
  have hc : ContinuousOn H (Metric.closedBall 0 r) := by
    intro A hA
    exact (hreg A (ha A hA)).continuousAt.continuousWithinAt
  obtain ⟨B, hB, hmin⟩ := (isCompact_closedBall (0 : S → Vector) r).exists_isMinOn
    ⟨0, by simpa only [Metric.mem_closedBall, dist_self] using hr.le⟩ hc
  have hsize (o : S) : ‖B o‖ ≤ centerDisplacementBound α j θV θP := by
    let w (i : S) := rootWeight α n j o i
    have hw (i : S) : 0 ≤ w i := (rootWeight_pos α n j o i).le
    have hws (i : S) : w i ≤ 1 := rootWeight_le_one hα n j o i
    have hseg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖t • B‖ ≤ r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (ha B hB)
    have hgrad := weighted_gradient_lower H w B (fun t ht => hreg _ (hseg t ht)) (fun t ht => by
      rw [show H = fixedLogHamiltonian n j β α V ∘ freezeCoordinates S z from
        frozenTiltedLogHamiltonian_zero β α V ∅ 0 S z]
      exact frozenLogHamiltonian_weighted_gap_on_support n j hα hα8 hβ hthermal hθV' V S hV z
        (fun i hi => (hz i hi).trans (hθP'.trans hr')) o (t • B) B ((hseg t ht).trans hr'))
    have hs : |fderiv ℝ H 0 (scale (fun i => (w i)^2) B)| ≤
        (β*F)*∑ i, (w i)^2*‖B i‖ := by
      have hb := pinnedLogHamiltonian_zero_force_le_on_support n j hβ hα.le hα8 hθV hθP
        (hθP'.trans hrSmall) V S hV z hz (scale (fun i => (w i)^2) B)
      rw [show H = fixedLogHamiltonian n j β α V ∘ freezeCoordinates S z from
        frozenTiltedLogHamiltonian_zero β α V ∅ 0 S z]
      simpa only [F, scale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (w _))] using hb
    have hstat := weighted_stationary_of_isMinOn_closedBall H w B hr.le hw hws hB hmin
      ((hreg B (ha B hB)).differentiableAt (by norm_num))
    have hmass := mass_le_of_weighted_stationary H w B hκ hw hgrad hs hstat
    have hsingle : ‖B o‖^2 ≤ mass (scale w B) := by
      have h := single_le_sum
        (fun i (_ : i ∈ (univ : Finset S)) => sq_nonneg ‖scale w B i‖) (mem_univ o)
      simpa only [mass, scale, w, rootWeight_self, one_smul] using h
    have hcount : (∑ i : S, (w i)^2) ≤ M := sum_restricted_rootWeight_sq_le hα S o
    have hM : 0 ≤ M := (sum_nonneg (fun _ _ => sq_nonneg _)).trans hcount
    have hsq : (κ*‖B o‖)^2 ≤ (β*F*Real.sqrt M)^2 := by
      rw [mul_pow κ, mul_pow (β*F), Real.sq_sqrt hM]
      exact (mul_le_mul_of_nonneg_left hsingle (sq_nonneg κ)).trans
        (hmass.trans (mul_le_mul_of_nonneg_left hcount (sq_nonneg (β*F))))
    have hh := (sq_le_sq₀ (by positivity : 0 ≤ κ*‖B o‖)
      (by positivity : 0 ≤ β*F*Real.sqrt M)).mp hsq
    calc
      _ ≤ β*F*Real.sqrt M/κ := (le_div_iff₀ hκ).mpr (by simpa only [mul_comm ‖B o‖ κ] using hh)
      _ = _ := by
        unfold centerDisplacementBound
        dsimp only [κ, F, M]
        field_simp [hβ0.ne', hγ.ne']
  have hBn : ‖B‖ < r :=
    ((pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ r/2)).mpr
      (fun i => (hsize i).trans hmargin)).trans_lt (by linarith)
  have hnhds : Metric.closedBall (0 : S → Vector) r ∈ 𝓝 B :=
    mem_of_superset (Metric.isOpen_ball.mem_nhds (by simpa only [Metric.mem_ball,dist_zero_right] using hBn))
      Metric.ball_subset_closedBall
  have hstat : fderiv ℝ H B = 0 := (hmin.isLocalMin hnhds).fderiv_eq_zero
  exact ⟨B,hsize,hmin,hstat⟩

/-- The stationary center under a common retained curvature threshold. -/
theorem exists_pinned_stationary_center (n j : ℕ) {α β θV θP r : ℝ}
    (hα : 0 < α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate α j ≤ β)
    (hr : 0 < r) (hr' : r ≤ curvedRegularRadius α j)
    (hθV : 0 ≤ θV) (hθV' : θV ≤ curvedHessianRate α j/1728)
    (hθP : 0 ≤ θP) (hθP' : θP ≤ r)
    (hmargin : centerDisplacementBound α j θV θP ≤ r/2)
    (V : Field n)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤ θV)
    (S : Finset (NoiseIndex n j)) (z : HistoryTangent n j) (hz : ∀ i ∉ S, ‖z i‖ ≤ θP) :
    ∃ b : HistoryTangent n j,
      (∀ i ∉ S, b i = z i) ∧
      (∀ i ∈ S, ‖b i‖ ≤ centerDisplacementBound α j θV θP) ∧
      (∀ i, ‖b i‖ ≤ r) ∧
      (∀ i ∈ S, ∀ u, fderiv ℝ (fixedLogHamiltonian n j β α V) b (Pi.single i u) = 0) := by
  obtain ⟨B,hB,_,hstat⟩ := exists_pinned_stationary_center_on_support n j hα hα8 hβ hthermal
    hr hr' hθV hθV' hθP hθP' hmargin V S
    (fun p _ => referenceFamily_chord n V hθV hV (j+1) p) z hz
  let b := freezeCoordinates S z B
  have hb (i : NoiseIndex n j) : ‖b i‖ ≤ r := by
    rw [show b i = freezeCoordinates S z B i from rfl, freezeCoordinates_apply]
    split_ifs with hi
    · exact (hB ⟨i,hi⟩).trans (hmargin.trans (by linarith))
    · exact (hz i hi).trans hθP'
  refine ⟨b, fun i hi => by simp only [b, freezeCoordinates_apply, dite_eq_right hi],
    fun i hi => by simpa only [b, freezeCoordinates_apply, dite_eq_left hi] using hB ⟨i,hi⟩, hb, ?_⟩
  intro i hi u
  have hH : DifferentiableAt ℝ (fixedLogHamiltonian n j β α V) b :=
    (contDiffAt_logHamiltonian n j β α V b hr.le (hr'.trans (curvedRegularRadius_le α j))
      hb).differentiableAt (by norm_num)
  rw [← insertCoordinates_single S ⟨i,hi⟩ u,
    ← fderiv_comp_freezeCoordinates_apply S z (fixedLogHamiltonian n j β α V) B _ hH]
  exact congrArg (fun L : (S → Vector) →L[ℝ] ℝ => L (Pi.single ⟨i,hi⟩ u)) hstat

end Mettapedia.QuantumTheory.YangMills.WilsonWeightedHistoryCenter
