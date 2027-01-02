/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonWeightedHistoryHessian
import Mettapedia.QuantumTheory.YangMills.WilsonGaussianSourceLocality

/-!
# Upper curvature of the normalized Wilson history

The Hessian on the regular chart has a direct second-order upper bound.
The finest Wilson action uses its four-letter plaquette jets, and the
classical penalty uses its quadratic bound at the aligned history. The
temperature correction includes all kernel normalizers and the Haar
Jacobian. The upper bound holds also at curved retained fields.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Finset Filter
open scoped Classical Quaternion InnerProductSpace Topology ContDiff

namespace Mettapedia.QuantumTheory.YangMills.WilsonHistoryHessianUpper

open StrongCouplingCrossing (Link Plaquette linkAt holonomy)
open WilsonDyadicGeometry (scaleIndex)
open SU2WilsonBlockIntegration (potential potential_bounds)
open SU2WilsonCoordinates (quaternion Vector expChart scalar_eq_quaternion_re
  haarPotential contDiffAt_haarPotential)
open SU2WilsonAveragedBlock (Field)
open SU2WilsonAveragedLaplace (finestField historyPenalty historyPenalty_nonneg historyAction)
open SU2WilsonAveragedFixedRoot (fixedChart fixedChart_zero fixedRay aligned_fixedRay fixedChartAction
  referenceFamily)
open SU2WilsonAveragedHaarHistory (HistoryTangent historyPenalty_one)
open SU2HaarLaplace (coordinateMass)
open SU2WilsonAveragedNormalizerHessian (deriv_deriv_add_of_contDiffAt)
open SU2WilsonAveragedSmallFieldHessian
open WilsonHistoryLocalConfinement (curvedHessianRate curvedHessianRate_pos
  curvedRegularRadius curvedRegularRadius_pos confinementFactor)
open WilsonWeightedHistoryHessian (curvedRegularRadius_le)

private lemma wilson_ray_second_le (n j : ℕ) (V : Field n) (A : HistoryTangent n j) :
    deriv (deriv (fun t : ℝ =>
      SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1))
        (finestField n j (fixedChart n j V (t • A))))) 0 ≤ 216*coordinateMass A := by
  let U (t : ℝ) := finestField n j (fixedChart n j V (t • A))
  let a := fixedAmplitudes n j (fun i => 3*‖A i‖)
  let b := finestAmplitude n j a
  have hj : RelativeHistoryJet n j (fun t => fixedChart n j V (t • A)) (fixedRay n j V A) a 0 := by
    simpa only [zero_add, mul_zero] using
      relative_fixedChart_ray n j V 0 A (le_refl (0 : ℝ)) (by norm_num) (fun _ => by simp)
  let f (p : Plaquette 4 (scaleIndex n (j+1))) (t : ℝ) :=
    potential (holonomy (fun i => U t (linkAt p i)))
  have hJ (p : Plaquette 4 (scaleIndex n (j+1))) :=
    relativeUnitCurveJet_holonomy U (fun t => finestField n j (fixedRay n j V A t)) b
      (fun e => hj.finest e) p
  have hF : (fun t : ℝ => SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (U t)) =
      fun t => ∑ p, f p t := funext (fun t => SU2WilsonAssembly.ScaleTwo.totalAction_apply _ (U t))
  have hP (p : Plaquette 4 (scaleIndex n (j+1))) :
      deriv (deriv (f p)) 0 ≤ (∑ i : Fin 4, b (linkAt p i))^2 := by
    dsimp only [f]
    simp_rw [SU2WilsonBlockIntegration.Thermal.potential_eq, scalar_eq_quaternion_re]
    rw [deriv2_oneMinusReal (hJ p).left.smooth]
    let q := deriv (deriv (fun t => quaternion (holonomy (fun i => U t (linkAt p i))))) 0
    have hb : |q.re| ≤ ‖q‖ := by
      simpa only [SU2WilsonAveragedHessian.inner_one, norm_one, one_mul] using
        abs_real_inner_le_norm (1 : ℍ) q
    exact ((neg_le_abs q.re).trans hb).trans (hJ p).left.acceleration
  change deriv (deriv (fun t => SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (U t))) 0 ≤ _
  rw [hF, deriv2_sum f (fun p => (SU2WilsonAveragedHessian.contDiff_potential _ (hJ p).left.smooth).contDiffAt)]
  calc
    _ ≤ ∑ p, (∑ i : Fin 4, b (linkAt p i))^2 := sum_le_sum (fun p _ => hP p)
    _ ≤ ∑ p, 4*∑ i : Fin 4, (b (linkAt p i))^2 := by
      apply sum_le_sum
      intro p _
      simpa only [card_univ, Fintype.card_fin, Nat.cast_ofNat] using
        sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i : Fin 4 => b (linkAt p i))
    _ = 24*MaxwellAveragedGap.mass b := by
      rw [← mul_sum, SU2WilsonAveragedCurvature.sum_linkAt_total (fun e => (b e)^2)]
      unfold MaxwellAveragedGap.mass
      ring
    _ ≤ 24*historyAmplitudeMass n j a :=
      mul_le_mul_of_nonneg_left (finestAmplitude_mass_le n j a) (by norm_num)
    _ = _ := by dsimp only [a]; rw [fixedAmplitudes_three_mass]; ring

private lemma penalty_ray_second_le (n j : ℕ) (V : Field n) (A : HistoryTangent n j) :
    deriv (deriv (fun t : ℝ => historyPenalty n j (V, fixedChart n j V (t • A)))) 0 ≤
      (9/2)*coordinateMass A := by
  let F (t : ℝ) := historyPenalty n j (V, fixedChart n j V (t • A))
  let a := fixedAmplitudes n j (fun i => 3*‖A i‖)
  have hj : RelativeHistoryJet n j (fun t => fixedChart n j V (t • A)) (fixedRay n j V A) a 0 := by
    simpa only [zero_add, mul_zero] using
      relative_fixedChart_ray n j V 0 A (le_refl (0 : ℝ)) (by norm_num) (fun _ => by simp)
  have hreg : ContDiffAt ℝ 2 F 0 :=
    (historyPenalty_pair_regular n j _ _ a (fun _ => V) (fun _ => V) (fun _ => 0)
      le_rfl (by norm_num) hj (fun l => RelativeUnitCurveJet.const (V l) 0)
      (aligned_fixedRay n j V A)).1
  have h0 : F 0 = 0 := by
    simp only [F, zero_smul, fixedChart_zero, historyPenalty_one]
  have hmin : IsLocalMin F 0 := Filter.Eventually.of_forall (fun t => by
    rw [h0]
    exact historyPenalty_nonneg n j (V, fixedChart n j V (t • A)))
  have hlim := SU2HaarLaplace.tendsto_div_sq_of_contDiffAt hreg h0 hmin.deriv_eq_zero
  have hbound : ∀ᶠ t : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0,
      (t^2)⁻¹ * F t ≤ (9/4)*coordinateMass A := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    let u : SU2WilsonAveragedRootedHistory.NoiseConfig n j := fun i => expChart ((t • A) i)
    have hp := SU2WilsonAveragedRegional.historyPenalty_flat_noise_upper n j V u
    have hnon : 0 ≤ ∑ e : Link 4 (scaleIndex n (j+1)), potential
        (finestField n j (SU2WilsonAveragedFixedRoot.fixedRootMap n j V u) e *
          (SU2WilsonAveragedFixedRoot.referenceFamily n V (j+1) e)⁻¹) :=
      sum_nonneg (fun _ _ => (potential_bounds _).1)
    have he : F t ≤ (9/2)*SU2WilsonAveragedRootedHistory.noisePotential n j u := by
      change F t+4*_≤_ at hp
      linarith only [hp, hnon]
    have hpot : SU2WilsonAveragedRootedHistory.noisePotential n j u ≤ (t^2/2)*coordinateMass A := by
      unfold SU2WilsonAveragedRootedHistory.noisePotential coordinateMass
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      simp only [u, Pi.smul_apply, SU2WilsonCoordinates.potential_expChart,
        norm_smul, Real.norm_eq_abs, abs_of_pos ht']
      linarith only [Real.one_sub_sq_div_two_le_cos (x := t*‖A i‖)]
    calc
      _ ≤ (t^2)⁻¹ * ((9/2)*((t^2/2)*coordinateMass A)) :=
        mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hpot (by norm_num))) (by positivity)
      _ = _ := by
        field_simp [ht'.ne']
        ring
  have h := le_of_tendsto hlim hbound
  change deriv (deriv F) 0 ≤ _
  linarith only [h]

theorem fixedChartAction_aligned_upper {α : ℝ} (hα : 0 ≤ α)
    (n j : ℕ) (V : Field n) (A : HistoryTangent n j) :
    deriv (deriv (fun t : ℝ => fixedChartAction n j α V (t • A))) 0 ≤
      (216+(9/2)*α)*coordinateMass A := by
  let U (t : ℝ) := finestField n j (fixedChart n j V (t • A))
  let W (t : ℝ) := SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (U t)
  let P (t : ℝ) := historyPenalty n j (V, fixedChart n j V (t • A))
  have hW : ContDiffAt ℝ 2 W 0 :=
    (wilsonCurve_contDiff _ (fun e => SU2WilsonAveragedFixedRoot.contDiff_finest_fixedRay n j V A e)).contDiffAt
  have hP : ContDiffAt ℝ 2 (fun t : ℝ => α*P t) 0 := by
    have hf : ContDiffAt ℝ 2 (fun t : ℝ => fixedChartAction n j α V (t • A)) 0 := by
      simpa only [zero_add] using
        fixedChartAction_regular (α := α) n j V 0 A (le_refl (0 : ℝ)) (by norm_num) (fun _ => by simp)
    exact (hf.sub hW).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun t => by change α*P t = W t+α*P t-W t; ring))
  change deriv (deriv (fun t : ℝ => W t+α*P t)) 0 ≤ _
  rw [deriv_deriv_add_of_contDiffAt hW hP, deriv2_const_mul]
  have hw := wilson_ray_second_le n j V A
  have hp := mul_le_mul_of_nonneg_left (penalty_ray_second_le n j V A) hα
  change deriv (deriv W) 0 ≤ _ at hw
  change α*deriv (deriv P) 0 ≤ _ at hp
  nlinarith only [hw, hp]

/-- The upper bound is uniform over the retained field, volume and history
depth. Every derivative is of the literal normalized log Hamiltonian. -/
theorem fixedLogHamiltonian_upper {α β : ℝ} (hα : 0 < α) (hα8 : α ≤ 8) (n j : ℕ)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate α j ≤ β)
    (V : Field n) (B A : HistoryTangent n j) (hB : ∀ i, ‖B i‖ ≤ curvedRegularRadius α j) :
    deriv (deriv (fun t : ℝ => fixedLogHamiltonian n j β α V (B+t • A))) 0 ≤
      (256*β)*coordinateMass A := by
  let γ := curvedHessianRate α j
  let r := curvedRegularRadius α j
  let M := coordinateMass A
  have hM : 0 ≤ M := sum_nonneg (fun _ _ => sq_nonneg _)
  have hγ : 0 < γ := curvedHessianRate_pos hα j
  have hγle : γ ≤ 1 := by
    dsimp only [γ, curvedHessianRate]
    apply (div_le_one (by positivity [WilsonHistoryLocalConfinement.confinementFactor_pos hα j])).mpr
    have hc := WilsonHistoryLocalConfinement.confinementFactor_one_le hα j
    have hp : 4 ≤ Real.pi^2 := by nlinarith [Real.two_le_pi]
    exact hp.trans (le_mul_of_one_le_right (sq_nonneg _) hc)
  have hβ : 0 ≤ β := (div_nonneg (by positivity) hγ.le).trans hthermal
  have hrad : 16777216*(1+α)*r ≤ γ/8 := by
    have h := (le_div_iff₀ (show 0 < 8*16777216*(1+α) by positivity)).mp
      (min_le_right (1/128:ℝ) (γ/(8*16777216*(1+α))))
    change r*(8*16777216*(1+α)) ≤ γ at h
    linarith only [h]
  have hδ : 4194304+64*Real.exp 2 ≤ β*γ/4 := by
    have h := (div_le_iff₀ hγ).mp hthermal
    linarith only [h]
  have hR0 := (curvedRegularRadius_pos hα j).le
  have hR := curvedRegularRadius_le α j
  let D := deriv (deriv (fun t : ℝ => fixedChartAction n j α V (B+t • A))) 0
  have hD : D ≤ (216+(9/2)*α+γ/8)*M := by
    have h := (abs_le.mp (fixedChartAction_hessian_variation hα.le n j V B A hR0 hR hB)).2
    change D-deriv (deriv (fun t : ℝ => fixedChartAction n j α V (t • A))) 0 ≤ 16777216*(1+α)*r*M at h
    linarith only [h, fixedChartAction_aligned_upper hα.le n j V A,
      mul_le_mul_of_nonneg_right hrad hM]
  have hH := (abs_le.mp (fixedLogHamiltonian_second_error n j
    (mul_nonneg hα.le hβ) V B A hR0 hR hB)).2
  change deriv (deriv (fun t : ℝ => fixedLogHamiltonian n j β α V (B+t • A))) 0-β*D ≤
    (4194304+64*Real.exp 2)*M at hH
  have hA : 216+(9/2)*α+γ/8+γ/4 ≤ 256 := by linarith only [hα8, hγle]
  change _ ≤ 256*β*M
  nlinarith only [hH, mul_le_mul_of_nonneg_left hD hβ, mul_le_mul_of_nonneg_right hδ hM,
    mul_le_mul_of_nonneg_right hA (mul_nonneg hβ hM)]

section Spatial

open SU2WilsonAveragedRootedHistory (NoiseIndex)
open SU2WilsonAveragedResolvent (origin)
open SU2WilsonAveragedRegional (collar touching factorSupport card_collar_le
  subset_collar fixedCost_update_difference fineSupport)
open WilsonCurrentSourceGeometry (factorSupport_distance)
open SU2WilsonAveragedSmallFieldVariance (contDiffAt_logHamiltonian)
open WilsonHistoryLocalConfinement (fixedLogHamiltonian_curved_gap_on_support
  fluctuationPlaquettes referenceFamily_chord_le)
open WilsonCurrentScoreForcing (mask mask_apply)
open WilsonWeightedHistoryHessian (entryMajorant abs_fixedLogHamiltonian_entry_le)
open Mettapedia.ProbabilityTheory.LocalConvexity (mass scale localWeight bilinear_single_bound
  exp_distance_oscillation weighted_coercivity)
open Mettapedia.ProbabilityTheory.LogConcave (hessian_comp_affine_apply_on_open)

private lemma mask_eq_of_support (n j : ℕ) (S : Finset (NoiseIndex n j))
    (X : HistoryTangent n j) (hX : ∀ i ∉ S, X i = 0) : mask S X = X := by
  funext i
  by_cases hi : i ∈ S <;> simp [mask_apply, hi, hX]

/-- The compressed log Hessian depends on the roots in the actual factor
collar. Agreement of the exterior there suffices for exact equality. -/
theorem fixedLogHamiltonian_hessian_eq_of_collar (n j : ℕ) (β α : ℝ) (V : Field n)
    (S : Finset (NoiseIndex n j)) (B C A D : HistoryTangent n j)
    (hB : ∀ i, ‖B i‖ < Real.pi) (hC : ∀ i, ‖C i‖ < Real.pi)
    (hBC : ∀ i ∈ collar n j S, B i = C i)
    (hA : ∀ i ∉ S, A i = 0) (hD : ∀ i ∉ S, D i = 0) :
    fderiv ℝ (fderiv ℝ (fixedLogHamiltonian n j β α V)) B A D =
      fderiv ℝ (fderiv ℝ (fixedLogHamiltonian n j β α V)) C A D := by
  let H := fixedLogHamiltonian n j β α V
  let P := mask S
  let group (X : HistoryTangent n j) := fun i => expChart (X i)
  have hup (E X : HistoryTangent n j) :
      Function.updateFinset (group E) S (fun i : S => group (P X + E) i) = group (P X + E) := by
    funext i
    by_cases hi : i ∈ S <;> simp [Function.updateFinset, hi, P, group, mask_apply]
  have hfull (X : HistoryTangent n j) : H (P X + B) - H (P X + C) = H B - H C := by
    have hal (X : HistoryTangent n j) (i : S) : group (P X + B) i = group (P X + C) i := by
      simp only [group, Pi.add_apply, hBC i (subset_collar n j S i.property)]
    have h := fixedCost_update_difference n j β α V S (group B) (group C)
      (fun i hi _ => congrArg expChart (hBC i hi))
      (fun i => group (P X + B) i) (fun i => group (P 0 + B) i)
    rw [hup, funext (hal X), hup, hup, funext (hal 0), hup, map_zero, zero_add, zero_add] at h
    have hj : (∑ i, haarPotential ((P X + B) i)) - ∑ i, haarPotential ((P X + C) i) =
        (∑ i, haarPotential (B i)) - ∑ i, haarPotential (C i) := by
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ S
      · simp [Pi.add_apply, hBC i (subset_collar n j S hi)]
      · simp [P, mask_apply, hi, Pi.add_apply]
    change fixedChartCost n j β α V (P X + B) - fixedChartCost n j β α V (P X + C) =
      fixedChartCost n j β α V B - fixedChartCost n j β α V C at h
    dsimp only [H, fixedLogHamiltonian]
    linarith only [h, hj]
  have hF : ContDiffOn ℝ 2 H (Metric.ball (0 : HistoryTangent n j) Real.pi) := by
    intro X hX
    have hx : ‖X‖ < Real.pi := by simpa only [Metric.mem_ball, dist_zero_right] using hX
    have hJ : ContDiffAt ℝ 2 (fun Y : HistoryTangent n j => ∑ i, haarPotential (Y i)) X :=
      ContDiffAt.sum (fun i _ => ContDiffAt.comp (g := haarPotential) X
        ((contDiffAt_haarPotential ((norm_le_pi_norm X i).trans_lt hx)).of_le (by simp))
        (contDiff_apply ℝ (fun _ => Vector) i).contDiffAt)
    exact (((WilsonHaarCompensation.contDiff_fixedChartCost n j β α V).of_le
      (by simp)).contDiffAt.add hJ).contDiffWithinAt
  have hball (E : HistoryTangent n j) (hE : ∀ i, ‖E i‖ < Real.pi) :
      P 0 + E ∈ Metric.ball 0 Real.pi := by
    simp only [map_zero, zero_add, Metric.mem_ball, dist_zero_right]
    exact (pi_norm_lt_iff Real.pi_pos).mpr hE
  have hb := hessian_comp_affine_apply_on_open H P B Metric.isOpen_ball hF 0 A D (hball B hB)
  have hc := hessian_comp_affine_apply_on_open H P C Metric.isOpen_ball hF 0 A D (hball C hC)
  rw [map_zero, zero_add, show P A = A from mask_eq_of_support n j S A hA,
    show P D = D from mask_eq_of_support n j S D hD] at hb hc
  have he : (fun X => H (P X + B)) = fun X => H (P X + C) + (H B - H C) :=
    funext (fun X => by linarith only [hfull X])
  have hd : fderiv ℝ (fun X => H (P X + C) + (H B - H C)) =
      fderiv ℝ (fun X => H (P X + C)) := funext (fun _ => fderiv_add_const _)
  rw [he, hd] at hb
  exact hb.symm.trans hc

private lemma mem_singleton_collar_iff (n j : ℕ) (i k : NoiseIndex n j) :
    k ∈ collar n j {i} ↔ k = i ∨ ∃ f, i ∈ factorSupport n j f ∧ k ∈ factorSupport n j f := by
  simp only [collar, touching, mem_union, mem_singleton, mem_biUnion, mem_filter,
    mem_univ, true_and, Finset.Nonempty, mem_inter]
  simp only [exists_eq_right]

private def localEntry (n j : ℕ) (i k : NoiseIndex n j) : ℝ :=
  if k ∈ collar n j {i} then 512 else 0

private lemma localEntry_nonneg (n j : ℕ) (i k : NoiseIndex n j) : 0 ≤ localEntry n j i k := by
  unfold localEntry
  positivity

private lemma localEntry_comm (n j : ℕ) (i k : NoiseIndex n j) :
    localEntry n j i k = localEntry n j k i := by
  unfold localEntry
  simp only [mem_singleton_collar_iff, eq_comm, and_comm]

private lemma localEntry_dist (n j : ℕ) (i k : NoiseIndex n j)
    (h : localEntry n j i k ≠ 0) : dist (origin n j i) (origin n j k) ≤ 4 := by
  have hk : k ∈ collar n j {i} := by
    by_contra hk
    exact h (by simp [localEntry, hk])
  rcases (mem_singleton_collar_iff n j i k).mp hk with rfl | ⟨f, hi, hk⟩
  · simp
  · exact factorSupport_distance n j f i k hi hk

/-- A row meets at most 2212 roots and a mixed derivative costs at most 512. -/
def secondRowBudget : ℝ := 512*2212

private lemma localEntry_row (n j : ℕ) (i : NoiseIndex n j) :
    (∑ k, localEntry n j i k) ≤ secondRowBudget := by
  have hc : ((collar n j {i}).card : ℝ) ≤ 2212 := by
    exact_mod_cast (by simpa only [card_singleton, mul_one] using card_collar_le n j {i})
  unfold localEntry secondRowBudget
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  nlinarith only [hc]

/-- A regular curved history has the same mixed-entry locality as the
exact Wilson and normalized-kernel factors. -/
private lemma abs_fixedLogHamiltonian_localEntry_le {α β : ℝ} (hα : 0 < α) (hα8 : α ≤ 8)
    (n j : ℕ) (hβ : 1 ≤ β)
    (V : Field n) (B : HistoryTangent n j)
    (hB : ∀ i, ‖B i‖ ≤ curvedRegularRadius α j)
    (S : Finset (NoiseIndex n j))
    (hdiag : ∀ A : HistoryTangent n j, (∀ i ∉ S, A i = 0) →
      |fderiv ℝ (fderiv ℝ (fixedLogHamiltonian n j β α V)) B A A| ≤ (256*β)*mass A)
    (i k : NoiseIndex n j) (hi : i ∈ S) (hkS : k ∈ S) (u v : Vector) :
    |fderiv ℝ (fderiv ℝ (fixedLogHamiltonian n j β α V)) B (Pi.single i u) (Pi.single k v)| ≤
      β*localEntry n j i k*‖u‖*‖v‖ := by
  let H := fixedLogHamiltonian n j β α V
  have hR := curvedRegularRadius_le α j
  by_cases hk : k ∈ collar n j {i}
  · have hH : ContDiffAt ℝ 2 H B :=
      contDiffAt_logHamiltonian n j β α V B (curvedRegularRadius_pos hα j).le hR hB
    have hsym := hH.isSymmSndFDerivAt (by norm_num)
    let P := mask S
    let K := (fderiv ℝ (fderiv ℝ H) B).bilinearComp P P
    have hM : 0 ≤ 256*β := by linarith
    have hd (A : HistoryTangent n j) : |K A A| ≤ (256*β)*mass A := by
      change |fderiv ℝ (fderiv ℝ H) B (P A) (P A)| ≤ _
      apply (hdiag (P A) (fun l hl => by simp [P, mask_apply, hl])).trans
      apply mul_le_mul_of_nonneg_left _ hM
      apply sum_le_sum
      intro l _
      by_cases hl : l ∈ S <;> simp [P, mask_apply, hl]
    have hm := bilinear_single_bound K hM (fun X Y => hsym.eq (P X) (P Y)) hd i k u v
    have hp (l : NoiseIndex n j) (hl : l ∈ S) (x : Vector) :
        P (Pi.single l x) = Pi.single l x := by
      apply mask_eq_of_support n j S
      intro z hz
      have hne : z ≠ l := fun h => hz (h.symm ▸ hl)
      rw [Pi.single_eq_of_ne hne]
    change |fderiv ℝ (fderiv ℝ H) B (P (Pi.single i u)) (P (Pi.single k v))| ≤ _ at hm
    rw [hp i hi, hp k hkS] at hm
    rw [localEntry, ite_eq_left hk]
    exact hm.trans_eq (by ring)
  · have hik : i ≠ k := fun h => hk ((mem_singleton_collar_iff n j i k).mpr (Or.inl h.symm))
    have hf (f : SU2WilsonAveragedRegional.FactorIndex n j) :
        ¬ (i ∈ factorSupport n j f ∧ k ∈ factorSupport n j f) :=
      fun h => hk ((mem_singleton_collar_iff n j i k).mpr (Or.inr ⟨f, h⟩))
    have hm := abs_fixedLogHamiltonian_entry_le n j hα.le hα8 hβ V B
      (fun l => (hB l).trans hR) i k u v
    simpa only [entryMajorant, hf, hik, ite_false, sum_const_zero, add_zero, mul_zero, zero_mul,
      localEntry, hk] using hm

/-- A log weight with projected oscillation at most the stated rate
preserves the same mixed Hessian reserve. -/
private theorem fixedLogHamiltonian_weighted_gap_log_on_support {α β : ℝ}
    (hα : 0 < α) (hα8 : α ≤ 8)
    (n j : ℕ) (hβ : 1 ≤ β)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate α j ≤ β)
    (V : Field n) (S : Finset (NoiseIndex n j)) (B A : HistoryTangent n j)
    (hA : ∀ i ∉ S, A i = 0)
    (hB : ∀ i, ‖B i‖ ≤ curvedRegularRadius α j)
    (hV : ∀ p : Plaquette 4 (scaleIndex n (j + 1)), p ∉ fluctuationPlaquettes n j →
      (∃ i ∈ S, i ∈ fineSupport n j p) →
        ‖quaternion (holonomy (fun i => referenceFamily n V (j + 1) (linkAt p i))) - 1‖ ≤
          curvedHessianRate α j/1728)
    {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1/16) (hrow : 32*a*secondRowBudget ≤ curvedHessianRate α j)
    (f : Link 4 n → ℝ) (hf : ∀ i k, |f i-f k| ≤ a*dist i k) :
    let w (i : NoiseIndex n j) := Real.exp (f (origin n j i))
    (β*curvedHessianRate α j/4)*mass (scale w A) ≤
      fderiv ℝ (fderiv ℝ (fixedLogHamiltonian n j β α V)) B A (scale (fun i => (w i)^2) A) := by
  intro w
  let H := fixedLogHamiltonian n j β α V
  let e (i k : NoiseIndex n j) := β*localEntry n j i k
  have hβ0 : 0 ≤ β := by linarith
  have hR := curvedRegularRadius_le α j
  have hH : ContDiffAt ℝ 2 H B :=
    contDiffAt_logHamiltonian n j β α V B (curvedRegularRadius_pos hα j).le hR hB
  have hsym := hH.isSymmSndFDerivAt (by norm_num)
  have hdiag (X : HistoryTangent n j) (hX : ∀ i ∉ S, X i = 0) :
      |fderiv ℝ (fderiv ℝ H) B X X| ≤ (256*β)*mass X := by
    have hl := fixedLogHamiltonian_curved_gap_on_support hα j hthermal n V S B X hX hB hV
    have hu := fixedLogHamiltonian_upper hα hα8 n j hthermal V B X hB
    rw [deriv2_ray_at hH X] at hl hu
    have hM : 0 ≤ coordinateMass X := sum_nonneg (fun _ _ => sq_nonneg _)
    rw [abs_of_nonneg ((mul_nonneg (by positivity [curvedHessianRate_pos hα j]) hM).trans hl)]
    exact hu
  have hgap := fixedLogHamiltonian_curved_gap_on_support hα j hthermal n V S B (scale w A)
    (fun i hi => by simp [scale, hA i hi]) hB hV
  rw [deriv2_ray_at hH] at hgap
  have he (i : NoiseIndex n j) : (∑ k, e i k) ≤ β*secondRowBudget := by
    simpa only [e, ← mul_sum] using mul_le_mul_of_nonneg_left (localEntry_row n j i) hβ0
  have hosc (i k : NoiseIndex n j) (hk : e i k ≠ 0) : |w i-w k| ≤ (8*a)*w k := by
    have hd := localEntry_dist n j i k (fun h => hk (by simp [e,h]))
    have ht := (hf (origin n j i) (origin n j k)).trans (mul_le_mul_of_nonneg_left hd ha0)
    have hh := Real.abs_exp_sub_one_le (ht.trans (by linarith : a*4 ≤ 1))
    have he : w i-w k = w k*(Real.exp (f (origin n j i)-f (origin n j k))-1) := by
      dsimp only [w]
      rw [mul_sub,mul_one,← Real.exp_add,add_sub_cancel]
    rw [he, abs_mul, abs_of_pos (Real.exp_pos _)]
    simpa only [w, mul_assoc, mul_left_comm, mul_comm, show (2:ℝ)*4=8 by norm_num] using
      (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ)≤2)))
        (Real.exp_nonneg (f (origin n j k))))
  have hentry (i k : NoiseIndex n j) :
      |fderiv ℝ (fderiv ℝ H) B (Pi.single i (A i)) (Pi.single k (A k))| ≤
        e i k*‖A i‖*‖A k‖ := by
    by_cases hi : i ∈ S
    · by_cases hk : k ∈ S
      · exact abs_fixedLogHamiltonian_localEntry_le hα hα8 n j hβ V B hB S hdiag i k hi hk _ _
      · simp [hA k hk]
    · simp [hA i hi]
  have ht := weighted_coercivity (fderiv ℝ (fderiv ℝ H) B) e w A
    (fun i k => mul_nonneg hβ0 (localEntry_nonneg n j i k)) (fun i => by dsimp only [w]; positivity)
    (by positivity : 0 ≤ 8*a) he
    (fun k => by simpa only [e, localEntry_comm n j _ k] using he k)
    hentry hosc hgap
  rw [hsym.eq (scale (fun i => (w i)^2) A) A] at ht
  refine le_trans ?_ ht
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun _ _ => sq_nonneg _))
  nlinarith only [mul_le_mul_of_nonneg_left hrow hβ0]

/-- A log weight with bounded projected oscillation preserves the
mixed Hessian reserve at uniformly bounded retained curvature. -/
theorem fixedLogHamiltonian_weighted_gap_log {α β : ℝ} (hα : 0 < α) (hα8 : α ≤ 8)
    (n j : ℕ) (hβ : 1 ≤ β)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate α j ≤ β)
    (V : Field n) (B A : HistoryTangent n j)
    (hB : ∀ i, ‖B i‖ ≤ curvedRegularRadius α j)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤
      curvedHessianRate α j/1728)
    {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1/16) (hrow : 32*a*secondRowBudget ≤ curvedHessianRate α j)
    (f : Link 4 n → ℝ) (hf : ∀ i k, |f i-f k| ≤ a*dist i k) :
    let w (i : NoiseIndex n j) := Real.exp (f (origin n j i))
    (β*curvedHessianRate α j/4)*mass (scale w A) ≤
      fderiv ℝ (fderiv ℝ (fixedLogHamiltonian n j β α V)) B A (scale (fun i => (w i)^2) A) :=
  fixedLogHamiltonian_weighted_gap_log_on_support hα hα8 n j hβ hthermal V univ B A (by simp) hB
    (fun p _ _ => referenceFamily_chord_le n V
      (div_nonneg (curvedHessianRate_pos hα j).le (by norm_num)) hV (j + 1) p) ha0 ha hrow f hf

/-- The same regular curved Hessian remains coercive under either sign of
a spatial weight. Its sufficient rate is linear in the gap divided by
the direct second-order row bound. -/
theorem fixedLogHamiltonian_weighted_gap {α β : ℝ} (hα : 0 < α) (hα8 : α ≤ 8)
    (n j : ℕ) (hβ : 1 ≤ β)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate α j ≤ β)
    (V : Field n) (B A : HistoryTangent n j)
    (hB : ∀ i, ‖B i‖ ≤ curvedRegularRadius α j)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤
      curvedHessianRate α j/1728) (o : Link 4 n)
    {a : ℝ} (ha : |a| ≤ 1/16) (hrow : 32 * |a| * secondRowBudget ≤ curvedHessianRate α j) :
    let w (i : NoiseIndex n j) := localWeight a o (origin n j i)
    (β*curvedHessianRate α j/4)*mass (scale w A) ≤
      fderiv ℝ (fderiv ℝ (fixedLogHamiltonian n j β α V)) B A (scale (fun i => (w i)^2) A) := by
  exact fixedLogHamiltonian_weighted_gap_log hα hα8 n j hβ hthermal V B A hB hV
    (abs_nonneg a) ha hrow (fun i => -a*dist o i) (fun i k => by
      rw [← mul_sub, abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left (by simpa only [dist_comm] using abs_dist_sub_le i k o)
        (abs_nonneg a))

open WilsonKineticReference (factorDecayRate factorDecayRate_pos factorRadius wilsonReserve)
open SU2WilsonAveragedGaussianAnalytic (precisionRadius referenceRadius referenceRadius_le_eighth
  gaugeMajorant regularMajorant regularMajorant_pos)
open WilsonGaussianSourceLocality (frozenSpatialRate frozenSpatialRate_pos)
open SU2WilsonAveragedConditionalLocality (conditionalInverseRate)

lemma factorDecayRate_small : factorDecayRate ≤ 1/(10:ℝ)^24 := by
  have hM : (65536:ℝ) ≤ gaugeMajorant := by unfold gaugeMajorant; nlinarith only [regularMajorant_pos]
  have hp : precisionRadius ≤ 1/(10:ℝ)^8 := by
    apply (show precisionRadius ≤ (1/132:ℝ)*referenceRadius/(8*gaugeMajorant) from min_le_right _ _).trans
    apply (div_le_iff₀ (by linarith only [hM])).mpr
    nlinarith only [hM, referenceRadius_le_eighth]
  have hf : factorRadius ≤ 4/(10:ℝ)^24 := by
    apply (show factorRadius ≤ wilsonReserve*precisionRadius/(8*1107296256) from min_le_right _ _).trans
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<8*1107296256)).mpr
    unfold wilsonReserve
    nlinarith only [hp]
  unfold factorDecayRate
  apply (div_le_iff₀ (by positivity [Real.pi_pos])).mpr
  nlinarith only [hf, Real.two_le_pi]

private lemma curvedHessianRate_entry_lower (j : ℕ) (hj : j ≤ 1) :
    1/(10:ℝ)^13 ≤ curvedHessianRate 4 j := by
  have hc : confinementFactor 4 j ≤ (10:ℝ)^12 := by
    interval_cases j <;> norm_num [confinementFactor, WilsonHistoryLocalConfinement.parentCurvatureFactor]
  have hp := pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2
  have hC := WilsonHistoryLocalConfinement.confinementFactor_pos (by norm_num : (0:ℝ)<4) j
  unfold curvedHessianRate
  apply (le_div_iff₀ (by positivity)).mpr
  norm_num at hp
  nlinarith only [mul_le_mul hp hc hC.le (by norm_num : (0:ℝ)≤16)]

/-- The compressed Hessian of the normalized history at the first two
levels has the same weighted reserve with a guard on the actual collar. -/
theorem fixedLogHamiltonian_at_thirtyTwo_frozen_rates_on_support (n j : ℕ) (hj : j ≤ 1) {β : ℝ}
    (hβ : 1 ≤ β)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate 4 j ≤ β)
    (V : Field n) (S : Finset (NoiseIndex n j)) (B A : HistoryTangent n j)
    (hA : ∀ i ∉ S, A i = 0)
    (hB : ∀ i, ‖B i‖ < Real.pi)
    (hguard : ∀ i ∈ collar n j S, ‖B i‖ ≤ curvedRegularRadius 4 j)
    (hV : ∀ p : Plaquette 4 (scaleIndex n (j + 1)), p ∉ fluctuationPlaquettes n j →
      (∃ i ∈ S, i ∈ fineSupport n j p) →
        ‖quaternion (holonomy (fun i => referenceFamily n V (j + 1) (linkAt p i))) - 1‖ ≤
          curvedHessianRate 4 j/1728)
    (f : Link 4 n → ℝ) (hf : ∀ i k, |f i-f k| ≤ 32*frozenSpatialRate*dist i k) :
    let w (i : NoiseIndex n j) := Real.exp (f (origin n j i))
    (β*curvedHessianRate 4 j/4)*mass (scale w A) ≤
      fderiv ℝ (fderiv ℝ (fixedLogHamiltonian n j β 4 V)) B A (scale (fun i => (w i)^2) A) := by
  intro w
  let C := mask (collar n j S) B
  have hC (i : NoiseIndex n j) : ‖C i‖ ≤ curvedRegularRadius 4 j := by
    by_cases hi : i ∈ collar n j S
    · simpa only [C, mask_apply, hi, ite_true] using hguard i hi
    · simp only [C, mask_apply, hi, ite_false, norm_zero]
      exact (curvedRegularRadius_pos (by norm_num) j).le
  have hc (i : NoiseIndex n j) : ‖C i‖ < Real.pi :=
    (hC i).trans_lt ((curvedRegularRadius_le 4 j).trans_lt (by linarith [Real.two_le_pi]))
  have he := fixedLogHamiltonian_hessian_eq_of_collar n j β 4 V S B C A
    (scale (fun i => (w i)^2) A) hB hc
    (fun i hi => by simp [C, mask_apply, hi]) hA (fun i hi => by simp [scale, hA i hi])
  rw [he]
  have hs : 32*frozenSpatialRate ≤ factorDecayRate/32 := by
    have h := min_le_left factorDecayRate conditionalInverseRate
    unfold frozenSpatialRate
    linarith only [h]
  have hsmall : 32*frozenSpatialRate ≤ (1/(10:ℝ)^24)/32 :=
    hs.trans (div_le_div_of_nonneg_right factorDecayRate_small (by norm_num))
  refine fixedLogHamiltonian_weighted_gap_log_on_support (a := 32*frozenSpatialRate) (by norm_num)
    (by norm_num) n j hβ hthermal V S C A hA hC hV
    (by positivity [frozenSpatialRate_pos]) ?_ ?_ f hf
  · exact hsmall.trans (by norm_num)
  · exact (show 32*(32*frozenSpatialRate)*secondRowBudget ≤ 1/(10:ℝ)^13 by
      unfold secondRowBudget
      norm_num at hsmall ⊢
      linarith only [hsmall]).trans (curvedHessianRate_entry_lower j hj)

/-- Log weights at thirty-two times the frozen rate on the full regular
chart of a one- or two-kernel history. -/
theorem fixedLogHamiltonian_at_thirtyTwo_frozen_rates_log (n j : ℕ) (hj : j ≤ 1) {β : ℝ}
    (hβ : 1 ≤ β)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate 4 j ≤ β)
    (V : Field n) (B A : HistoryTangent n j)
    (hB : ∀ i, ‖B i‖ ≤ curvedRegularRadius 4 j)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤
      curvedHessianRate 4 j/1728)
    (f : Link 4 n → ℝ) (hf : ∀ i k, |f i-f k| ≤ 32*frozenSpatialRate*dist i k) :
    let w (i : NoiseIndex n j) := Real.exp (f (origin n j i))
    (β*curvedHessianRate 4 j/4)*mass (scale w A) ≤
      fderiv ℝ (fderiv ℝ (fixedLogHamiltonian n j β 4 V)) B A (scale (fun i => (w i)^2) A) :=
  fixedLogHamiltonian_at_thirtyTwo_frozen_rates_on_support n j hj hβ hthermal V univ B A (by simp)
    (fun i => (hB i).trans_lt ((curvedRegularRadius_le 4 j).trans_lt (by linarith [Real.two_le_pi])))
    (fun i _ => hB i) (fun p _ _ => referenceFamily_chord_le n V
      (div_nonneg (curvedHessianRate_pos (by norm_num) j).le (by norm_num)) hV (j + 1) p) f hf

/-- Eight times the prescribed weight fits both one- and two-kernel histories.
The sign can be reversed to estimate growth away from a mark. -/
theorem fixedLogHamiltonian_at_eight_frozen_rates (n j : ℕ) (hj : j ≤ 1) {β : ℝ}
    (hβ : 1 ≤ β)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate 4 j ≤ β)
    (V : Field n) (B A : HistoryTangent n j)
    (hB : ∀ i, ‖B i‖ ≤ curvedRegularRadius 4 j)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤
      curvedHessianRate 4 j/1728) (o : Link 4 n)
    {a : ℝ} (ha : |a| ≤ 8*frozenSpatialRate) :
    let w (i : NoiseIndex n j) := localWeight a o (origin n j i)
    (β*curvedHessianRate 4 j/4)*mass (scale w A) ≤
      fderiv ℝ (fderiv ℝ (fixedLogHamiltonian n j β 4 V)) B A (scale (fun i => (w i)^2) A) := by
  have hs : |a| ≤ factorDecayRate/128 := by
    have h := min_le_left factorDecayRate conditionalInverseRate
    unfold frozenSpatialRate at ha
    linarith only [h, ha]
  have hsmall : |a| ≤ (1/(10:ℝ)^24)/128 :=
    hs.trans (div_le_div_of_nonneg_right factorDecayRate_small (by norm_num))
  apply fixedLogHamiltonian_weighted_gap (by norm_num) (by norm_num) n j hβ hthermal V B A hB hV o
  · exact hsmall.trans (by norm_num)
  · exact (show 32 * |a| * secondRowBudget ≤ 1/(10:ℝ)^13 by
      unfold secondRowBudget
      norm_num at hsmall ⊢
      linarith only [hsmall]).trans (curvedHessianRate_entry_lower j hj)

theorem fixedLogHamiltonian_at_four_frozen_rates (n j : ℕ) (hj : j ≤ 1) {β : ℝ}
    (hβ : 1 ≤ β)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate 4 j ≤ β)
    (V : Field n) (B A : HistoryTangent n j)
    (hB : ∀ i, ‖B i‖ ≤ curvedRegularRadius 4 j)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤
      curvedHessianRate 4 j/1728) (o : Link 4 n)
    {a : ℝ} (ha : |a| ≤ 4*frozenSpatialRate) :
    let w (i : NoiseIndex n j) := localWeight a o (origin n j i)
    (β*curvedHessianRate 4 j/4)*mass (scale w A) ≤
      fderiv ℝ (fderiv ℝ (fixedLogHamiltonian n j β 4 V)) B A (scale (fun i => (w i)^2) A) :=
  fixedLogHamiltonian_at_eight_frozen_rates n j hj hβ hthermal V B A hB hV o
    (ha.trans (by linarith only [WilsonGaussianSourceLocality.frozenSpatialRate_pos]))

end Spatial

end Mettapedia.QuantumTheory.YangMills.WilsonHistoryHessianUpper
