/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonHistoryCollarConcentration
import Mettapedia.QuantumTheory.YangMills.WilsonCollarWindingSource
import Mettapedia.ProbabilityTheory.CutoffAvoidance

/-!
# Separating local weights in the full Wilson history

Hold the full support of a local reweighting before estimating a remote
root-potential moment. The weight then stays outside the normalized
conditional integral, so its amplitude does not enter the tail.
The complete winding energy admits an explicitly priced split for two
separated reset windows. The cutoff difference in the two-replica
connection estimate pays the Bernoulli divisor of a conditional score
increment.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset MeasureTheory
open scoped Classical Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonSeparatedSourcePressure

open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open SU2WilsonAveragedBlock (Field)
open SU2WilsonAveragedEntropy (normalizerThreshold historyCost_multiplicative)
open SU2WilsonAveragedFiniteEnergy (fixedWeight_pos)
open SU2WilsonAveragedFixedRoot (fixedWeight)
open SU2WilsonAveragedResolvent (origin)
open SU2WilsonAveragedRootedHistory (NoiseIndex NoiseConfig)
open SU2WilsonAssembly.ScaleTwo (totalAction)
open SU2WilsonBlockPilot (SU2)
open StrongCouplingCrossing (Link Plaquette)
open WilsonDyadicGeometry (doubleIndex)
open WilsonCollarWindingSource (mixed_source_delta_le_of_separated_exterior)
open WilsonHistoryCollarConcentration (integral_pinnedLaw pinnedLaw
  pinned_flat_local_exponential_moment_boundary pinnedShellBudget noiseSourceRate noiseSourceRate_pos
  selectedPotential continuous_selectedPotential shellBoundaryLoss)
open WilsonKineticWinding (integerEnergy)
open WilsonLocalResponse (DependsOn)
open WilsonPinnedIntegral (average average_mul_of_local pin integral_pin)

section FixedProfile

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace E]
  [CompactSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Positive continuous probes of the held coordinates detect a one-sided
bound on the partial integral at every profile. This uses full support of
the reference law and does not divide by a pinning probability. -/
theorem average_nonpos_of_local_probe (ν : Measure E) [IsProbabilityMeasure ν]
    [Measure.IsOpenPosMeasure ν] (J : Finset ι) (G : C(ι → E, ℝ))
    (hprobe : ∀ H : C(ι → E, ℝ), DependsOn J H → (∀ u, 0 ≤ H u) →
      (∫ u, (G * H) u ∂Measure.pi (fun _ : ι => ν)) ≤ 0) (b : ι → E) :
    average ν J G b ≤ 0 := by
  by_contra! h
  let F := average ν J G
  let H : C(ι → E, ℝ) := ⟨fun u => max (F u) 0, F.continuous.max continuous_const⟩
  have hH : DependsOn J H := by
    intro u v huv
    change max (F u) 0 = max (F v) 0
    rw [WilsonPinnedIntegral.average_local ν J G u v huv]
  have hi := hprobe H hH (fun u => le_max_right (F u) 0)
  rw [← WilsonPinnedIntegral.integral_average ν J (G * H), average_mul_of_local ν J G H hH] at hi
  have hp : 0 < ∫ u, (F * H) u ∂Measure.pi (fun _ : ι => ν) := by
    apply integral_pos_of_integrable_nonneg_nonzero (x := b) (F * H).continuous
      (integrable_continuous_fun _ (F * H).continuous)
    · intro u
      change 0 ≤ F u * max (F u) 0
      rcases le_total (F u) 0 with hu | hu
      · rw [max_eq_right hu, mul_zero]
      · exact mul_nonneg hu (le_max_right _ _)
    · change F b * max (F b) 0 ≠ 0
      exact (mul_pos h (h.trans_le (le_max_left _ _))).ne'
  exact hp.not_ge hi

/-- Uniform bounds under nonnegative local reweightings pass to an exact
fixed profile. The profile projection uses the same positive density as
the reweighted integrals. -/
theorem abs_weightedProject_sub_le_of_local_probes (ν : Measure E) [IsProbabilityMeasure ν]
    [Measure.IsOpenPosMeasure ν] (J : Finset ι) (W F : C(ι → E, ℝ))
    (hW : ∀ u, 0 < W u) (k ε : ℝ)
    (hprobe : ∀ H : C(ι → E, ℝ), DependsOn J H → (∀ u, 0 ≤ H u) →
      |∫ u, (W * H) u * (F u - k) ∂Measure.pi (fun _ : ι => ν)| ≤
        ε * ∫ u, (W * H) u ∂Measure.pi (fun _ : ι => ν)) (b : ι → E) :
    |WilsonPinnedIntegral.weightedProject ν W hW J F b - k| ≤ ε := by
  let μ := Measure.pi (fun _ : ι => ν)
  have hside (s : ℝ) (hs : s = 1 ∨ s = -1) :
      s * (WilsonPinnedIntegral.weightedProject ν W hW J F b - k) ≤ ε := by
    let G := W * (s • (F - ContinuousMap.const (ι → E) k) - ContinuousMap.const (ι → E) ε)
    have hG := average_nonpos_of_local_probe ν J G (fun H hH hp => by
      let a : C(ι → E, ℝ) := W * H * (F - ContinuousMap.const (ι → E) k)
      have hEq : G * H = s • a - ε • (W * H) := by
        ext u
        simp only [G, a, ContinuousMap.mul_apply, ContinuousMap.sub_apply,
          ContinuousMap.const_apply, ContinuousMap.smul_apply, smul_eq_mul]
        ring
      rw [hEq]
      change (∫ u, s * a u - ε * (W * H) u ∂μ) ≤ 0
      rw [integral_sub ((integrable_continuous_fun μ a.continuous).const_mul s)
        ((integrable_continuous_fun μ (W * H).continuous).const_mul ε), integral_const_mul,
        integral_const_mul, sub_nonpos]
      have hbound := hprobe H hH hp
      change |∫ u, a u ∂μ| ≤ ε * ∫ u, (W * H) u ∂μ at hbound
      rcases hs with rfl | rfl
      · simpa only [one_mul] using (le_abs_self _).trans hbound
      · simpa only [neg_mul, one_mul] using (neg_le_abs _).trans hbound) b
    let A := average ν J W b
    have hA : 0 < A := WilsonPinnedIntegral.average_pos ν J W hW b
    have hproj := congrArg (fun M : C(ι → E, ℝ) => M b)
      (WilsonPinnedIntegral.average_mul_weightedProject ν W hW J F)
    change A * WilsonPinnedIntegral.weightedProject ν W hW J F b = average ν J (W * F) b at hproj
    have hEq : G = s • (W * F) - (s * k + ε) • W := by
      ext u
      simp only [G, ContinuousMap.mul_apply, ContinuousMap.sub_apply,
        ContinuousMap.const_apply, ContinuousMap.smul_apply, smul_eq_mul]
      ring
    rw [hEq, WilsonPinnedIntegral.average_apply] at hG
    change (∫ u, s * (W * F) (pin J b u) - (s * k + ε) * W (pin J b u) ∂μ) ≤ 0 at hG
    have hpin : Continuous (pin J b : (ι → E) → ι → E) :=
      (WilsonPinnedIntegral.pinMap J).continuous.comp (continuous_const.prodMk continuous_id)
    have ha : Integrable (fun u => (W * F) (pin J b u)) μ :=
      integrable_continuous_fun μ ((W * F).continuous.comp hpin)
    have hb : Integrable (fun u => W (pin J b u)) μ :=
      integrable_continuous_fun μ (W.continuous.comp hpin)
    rw [integral_sub (ha.const_mul _) (hb.const_mul _), integral_const_mul, integral_const_mul] at hG
    change s * average ν J (W * F) b - (s * k + ε) * A ≤ 0 at hG
    rw [← hproj] at hG
    apply le_of_mul_le_mul_left _ hA
    nlinarith only [hG]
  exact abs_le.mpr ⟨by linarith only [hside (-1) (Or.inr rfl)],
    by simpa only [one_mul] using hside 1 (Or.inl rfl)⟩

/-- Restoring the Haar integration of the held profile changes a ratio of
fiber partitions by the ratio of the two exact marginal densities. Under
the actual profile law, switching to the reference profile law therefore
leaves the square of this density ratio. -/
theorem integral_fiberRatio_mul_profileDensity (ν : Measure E) [IsProbabilityMeasure ν]
    (J : Finset ι) (A B : C(ι → E, ℝ)) (hA : ∀ u, 0 < A u) (hB : ∀ u, 0 < B u)
    (F : (ι → E) → ℝ) :
    let μ := Measure.pi (fun _ : ι => ν)
    let Z := ∫ u, A u ∂μ
    let Zref := ∫ u, B u ∂μ
    let q := fun b => average ν J A b / Z
    let qref := fun b => average ν J B b / Zref
    (∫ b, F b * (average ν J A b / average ν J B b) * q b ∂μ) =
      (Z / Zref) * ∫ b, F b * (q b / qref b)^2 * qref b ∂μ := by
  intro μ Z Zref q qref
  have hZ : 0 < Z := WilsonBlockElimination.partition_pos μ A hA
  have hZref : 0 < Zref := WilsonBlockElimination.partition_pos μ B hB
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with b
  dsimp only [q, qref]
  field_simp [hZ.ne', hZref.ne', (WilsonPinnedIntegral.average_pos ν J B hB b).ne']

open WilsonBlockElimination (expectation expectation_add expectation_sub)
open WilsonPinnedIntegral (average_mul_weightedProject expectation_weightedProject
  weightedProject weightedProject_local)

/-- A source with hidden reads acts on a held-coordinate test by its
conditional likelihood. The original source partition still fixes the
normalization. -/
theorem expectation_mul_projected_source_likelihood (ν : Measure E) [IsProbabilityMeasure ν]
    (J : Finset ι) (W F L : C(ι → E, ℝ)) (hW : ∀ u, 0 < W u)
    (hF : ∀ u, 0 < F u) (hL : DependsOn J L) :
    let μ := Measure.pi (fun _ : ι => ν)
    let c := (∫ u, W u ∂μ) / ∫ u, (W * F) u ∂μ
    expectation μ (average ν J W)
      ((ContinuousMap.const (ι → E) c * weightedProject ν W hW J F) * L) =
      expectation μ (W * F) L := by
  intro μ c
  have hZ := WilsonBlockElimination.partition_pos μ W hW
  unfold expectation
  rw [WilsonPinnedIntegral.integral_average]
  have hnum :
      (∫ u, average ν J W u *
        ((ContinuousMap.const (ι → E) c * weightedProject ν W hW J F) * L) u ∂μ) =
        c * ∫ u, (W * F) u * L u ∂μ := by
    have hpoint (u : ι → E) :
        average ν J W u *
          ((ContinuousMap.const (ι → E) c * weightedProject ν W hW J F) * L) u =
          c * (average ν J (W * F) * L) u := by
      have hav := congrArg (fun H : C(ι → E, ℝ) => H u) (average_mul_weightedProject ν W hW J F)
      simp only [ContinuousMap.mul_apply, ContinuousMap.const_apply] at hav ⊢
      rw [← hav]
      ring
    simp_rw [hpoint]
    rw [integral_const_mul, ← average_mul_of_local ν J (W * F) L hL,
      WilsonPinnedIntegral.integral_average]
    rfl
  rw [hnum]
  dsimp only [c]
  have hZF := WilsonBlockElimination.partition_pos μ (W * F)
    (fun u => mul_pos (hW u) (hF u))
  change (((∫ u, W u ∂μ) / ∫ u, (W * F) u ∂μ) *
    (∫ u, (W * F) u * L u ∂μ)) / (∫ u, W u ∂μ) =
    (∫ u, (W * F) u * L u ∂μ) / ∫ u, (W * F) u ∂μ
  field_simp [hZ.ne', hZF.ne']

/-- The projected likelihood loses exactly the conditional squared
fluctuation. The identity also applies to a general real mark. -/
theorem expectation_sq_eq_projected_sq_add_residual (ν : Measure E) [IsProbabilityMeasure ν]
    (J : Finset ι) (W F : C(ι → E, ℝ)) (hW : ∀ u, 0 < W u) :
    let μ := Measure.pi (fun _ : ι => ν)
    let P := weightedProject ν W hW J F
    expectation μ W (F ^ 2) =
      expectation μ (average ν J W) (P ^ 2) + expectation μ W ((F - P) ^ 2) := by
  intro μ P
  have hP : DependsOn J P := weightedProject_local ν W hW J F
  have hP2 : DependsOn J (⇑(P ^ 2 : C(ι → E, ℝ))) := by
    intro u v huv
    simp only [ContinuousMap.pow_apply, hP u v huv]
  have hproj (G : C(ι → E, ℝ)) (hG : DependsOn J G) :
      weightedProject ν W hW J (F * G) = P * G := by
    have hmul : average ν J W * weightedProject ν W hW J (F * G) =
        average ν J W * (P * G) := by
      calc
        _ = average ν J (W * (F * G)) := average_mul_weightedProject ν W hW J (F * G)
        _ = average ν J (W * F) * G := by
          rw [← mul_assoc, average_mul_of_local ν J (W * F) G hG]
        _ = _ := by rw [← average_mul_weightedProject ν W hW J F, mul_assoc]
    ext u
    exact mul_left_cancel₀ (WilsonPinnedIntegral.average_pos ν J W hW u).ne'
      (congrArg (fun H : C(ι → E, ℝ) => H u) hmul)
  have hFP : expectation μ W (F * P) = expectation μ (average ν J W) (P ^ 2) := by
    have he := expectation_weightedProject ν W hW J (F * P)
    rw [hproj P hP, ← pow_two] at he
    exact he.symm
  have hPP : expectation μ W (P ^ 2) = expectation μ (average ν J W) (P ^ 2) := by
    change (∫ u, (W * P ^ 2) u ∂μ) / (∫ u, W u ∂μ) =
      (∫ u, (average ν J W * P ^ 2) u ∂μ) / ∫ u, average ν J W u ∂μ
    rw [← average_mul_of_local ν J W (P ^ 2) hP2, WilsonPinnedIntegral.integral_average,
      WilsonPinnedIntegral.integral_average]
  have hsquare : (F - P) ^ 2 = F ^ 2 - (F * P + F * P) + P ^ 2 := by ring
  rw [hsquare, expectation_add, expectation_sub, expectation_add, hFP, hPP]
  ring

end FixedProfile

/-- In the actual normalized pinned Haar law, the remote moment bound
is uniform over all group values of the pins beyond the buffer. -/
theorem average_exp_potential_le (n j : ℕ) {α β : ℝ} (hα : 0 < α)
    (hβ : normalizerThreshold α 1 j ≤ β) (V : Field n) (hV : totalAction n V = 0)
    (P T : Finset (NoiseIndex n j)) (b : NoiseConfig n j) (R : ℕ)
    (hsep : ∀ i ∈ P, ∀ k ∈ T, 4 * (R : ℝ) < dist (origin n j k) (origin n j i)) :
    let W := fixedWeight n j β α V
    let f : C(NoiseConfig n j, ℝ) :=
      ⟨fun u => Real.exp (β * noiseSourceRate α j * selectedPotential T u), by fun_prop⟩
    average volume P (W * f) b ≤
      Real.exp ((2 * pinnedShellBudget α j 0 + 1 +
        β * noiseSourceRate α j * shellBoundaryLoss α j R) * T.card) *
        average volume P W b := by
  intro W f
  have h := pinned_flat_local_exponential_moment_boundary hα j hβ
    (by norm_num : (0 : ℝ) ≤ 0) R n V hV P T b
    (fun i hi k hk hd => (not_lt_of_ge hd (hsep i hi k hk)).elim)
  change (∫ u, f u ∂pinnedLaw n j β α V P b) ≤ _ at h
  rw [integral_pinnedLaw n j β α V P b f f.continuous.measurable] at h
  rw [WilsonPinnedIntegral.average_apply, WilsonPinnedIntegral.average_apply,
    integral_pin, integral_pin]
  have hZ : 0 < ∫ v, W (WilsonPinnedIntegral.fill P b v)
      ∂Measure.pi (fun _ : {i : NoiseIndex n j // i ∉ P} => volume) := by
    rw [← integral_pin, ← WilsonPinnedIntegral.average_apply]
    exact WilsonPinnedIntegral.average_pos volume P W (fixedWeight_pos n j β α V) b
  exact (div_le_iff₀ hZ).mp h

/-- Any nonnegative weight carried by the held roots cancels from the
remote moment comparison with the same full Haar normalizer. -/
theorem exp_potential_le_under_local_weight (n j : ℕ) {α β : ℝ} (hα : 0 < α)
    (hβ : normalizerThreshold α 1 j ≤ β) (V : Field n) (hV : totalAction n V = 0)
    (P T : Finset (NoiseIndex n j)) (R : ℕ)
    (hsep : ∀ i ∈ P, ∀ k ∈ T, 4 * (R : ℝ) < dist (origin n j k) (origin n j i))
    (H : C(NoiseConfig n j, ℝ)) (hH : DependsOn P H) (hH₀ : ∀ u, 0 ≤ H u) :
    let W := fixedWeight n j β α V
    (∫ u, W u * H u * Real.exp (β * noiseSourceRate α j * selectedPotential T u)) ≤
      Real.exp ((2 * pinnedShellBudget α j 0 + 1 +
        β * noiseSourceRate α j * shellBoundaryLoss α j R) * T.card) * (∫ u, W u * H u) := by
  intro W
  let f : C(NoiseConfig n j, ℝ) :=
    ⟨fun u => Real.exp (β * noiseSourceRate α j * selectedPotential T u), by fun_prop⟩
  let μ : Measure (NoiseConfig n j) := volume
  let c := Real.exp ((2 * pinnedShellBudget α j 0 + 1 +
    β * noiseSourceRate α j * shellBoundaryLoss α j R) * T.card)
  have hpoint (b : NoiseConfig n j) :
      (average volume P (W * f) * H) b ≤ c * (average volume P W * H) b := by
    simp only [ContinuousMap.mul_apply]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (average_exp_potential_le n j hα hβ V hV P T b R hsep)
      (hH₀ b)
  have hi := integral_mono
    (integrable_continuous_fun μ (average volume P (W * f) * H).continuous)
    ((integrable_continuous_fun μ (average volume P W * H).continuous).const_mul c) hpoint
  rw [integral_const_mul, ← average_mul_of_local volume P _ H hH,
    ← average_mul_of_local volume P _ H hH] at hi
  have hvol : μ = Measure.pi (fun _ : NoiseIndex n j => (volume : Measure SU2)) := volume_pi
  rw [hvol, WilsonPinnedIntegral.integral_average, WilsonPinnedIntegral.integral_average,
    ← hvol] at hi
  have he (u : NoiseConfig n j) : W u * f u * H u = W u * H u * f u := by ring
  simp only [ContinuousMap.mul_apply, he] at hi
  exact hi

/-- A remote potential event has the same normalized bound after any
nonnegative local weighting. The unnormalized form also allows weights
that vanish and needs no lower bound for their partition function. -/
theorem potential_pattern_mass_le_under_local_weight (n j : ℕ) {α β : ℝ} (hα : 0 < α)
    (hβ : normalizerThreshold α 1 j ≤ β) (V : Field n) (hV : totalAction n V = 0)
    (P T : Finset (NoiseIndex n j)) (R : ℕ)
    (hsep : ∀ i ∈ P, ∀ k ∈ T, 4 * (R : ℝ) < dist (origin n j k) (origin n j i))
    (H : C(NoiseConfig n j, ℝ)) (hH : DependsOn P H) (hH₀ : ∀ u, 0 ≤ H u)
    (v : ℝ) :
    let W := fixedWeight n j β α V
    (∫ u in {u | v * T.card ≤ selectedPotential T u}, W u * H u) ≤
      Real.exp ((2 * pinnedShellBudget α j 0 + 1 -
        β * noiseSourceRate α j * (v - shellBoundaryLoss α j R)) * T.card) *
        (∫ u, W u * H u) := by
  intro W
  let μ : Measure (NoiseConfig n j) := volume
  let t := β * noiseSourceRate α j
  let E := {u | v * T.card ≤ selectedPotential T u}
  have ht : 0 ≤ t := mul_nonneg
    (historyCost_multiplicative hα (by norm_num : (0 : ℝ) < 1) j hβ).1.le
    (noiseSourceRate_pos hα j).le
  have hE : MeasurableSet E := measurableSet_le measurable_const (continuous_selectedPotential T).measurable
  have hW (u : NoiseConfig n j) : 0 ≤ W u * H u :=
    mul_nonneg (fixedWeight_pos n j β α V u).le (hH₀ u)
  let J (u : NoiseConfig n j) := W u * H u * Real.exp (t * selectedPotential T u)
  have hJ : Integrable J μ := integrable_continuous_fun μ (by unfold J; fun_prop)
  have hpoint (u : NoiseConfig n j) :
      E.indicator (fun u => W u * H u) u ≤ Real.exp (-(t * v * T.card)) * J u := by
    by_cases hu : u ∈ E
    · rw [Set.indicator_of_mem hu]
      have hpu := mul_le_mul_of_nonneg_left (show v * T.card ≤ selectedPotential T u from hu) ht
      calc
        _ = (W u * H u) * 1 := (mul_one _).symm
        _ ≤ (W u * H u) * Real.exp (-(t * v * T.card) + t * selectedPotential T u) :=
          mul_le_mul_of_nonneg_left (Real.one_le_exp (by linarith only [hpu])) (hW u)
        _ = _ := by dsimp only [J]; rw [Real.exp_add]; ring
    · rw [Set.indicator_of_notMem hu]
      exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (hW u) (Real.exp_nonneg _))
  rw [← integral_indicator hE]
  calc
    _ ≤ Real.exp (-(t * v * T.card)) * (∫ u, J u ∂μ) := by
      rw [← integral_const_mul]
      exact integral_mono ((integrable_continuous_fun μ (W.continuous.mul H.continuous)).indicator hE)
        (hJ.const_mul _) hpoint
    _ ≤ _ := by
      have h := exp_potential_le_under_local_weight n j hα hβ V hV P T R hsep H hH hH₀
      refine (mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)).trans_eq ?_
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      dsimp only [t]
      ring

/-- The pressure equivalent of a bound on the relative connected mass.
The normalization is the sum of the two opposite-corner products. -/
theorem abs_log_crossRatio_le_of_connection {X Y ε : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hε : ε ≤ 1 / 2) (h : |X - Y| ≤ ε * (X + Y)) :
    |Real.log (X / Y)| ≤ 4 * ε := by
  let l := (X + Y) / 4
  have hl : 0 < l := by dsimp [l]; positivity
  have hsum : 0 ≤ X + Y := by positivity
  have he : |X - Y| ≤ (X + Y) / 2 := by
    linarith only [h, mul_le_mul_of_nonneg_right hε hsum]
  have hx : l ≤ X := by dsimp [l]; linarith only [(abs_le.mp he).1]
  have hy : l ≤ Y := by dsimp [l]; linarith only [(abs_le.mp he).2]
  rw [Real.log_div hX.ne' hY.ne']
  refine (WilsonBoundaryResponse.abs_log_sub_le hl hx hy).trans ?_
  apply (div_le_iff₀ hl).mpr
  dsimp only [l]
  linarith only [h, show 4 * ε * ((X + Y) / 4) = ε * (X + Y) by ring]

/-- The two-replica difference and its positive envelope have the exact
opposite-corner partition products as their masses. Use `e = -1` for
the difference and `e = 1` for the envelope. -/
theorem replica_partition_products {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : C(Ω, ℝ)) (F G : Bool → C(Ω, ℝ)) (e : ℝ) (he : e ^ 2 = 1) :
    let Z (a b : Bool) := ∫ u, W u * F a u * G b u ∂μ
    (∫ p, W p.1 * W p.2 * (F true p.1 * F false p.2 + e * (F true p.2 * F false p.1)) *
        (G true p.1 * G false p.2 + e * (G true p.2 * G false p.1)) ∂μ.prod μ) =
      2 * (Z true true * Z false false + e * (Z true false * Z false true)) := by
  intro Z
  let w (a b : Bool) : C(Ω, ℝ) := W * F a * G b
  let P (a b c d : Bool) (p : Ω × Ω) := w a b p.1 * w c d p.2
  have hP (a b c d : Bool) : Integrable (P a b c d) (μ.prod μ) :=
    (integrable_continuous_fun μ (w a b).continuous).mul_prod
      (integrable_continuous_fun μ (w c d).continuous)
  have hint (a b c d : Bool) : ∫ p, P a b c d p ∂μ.prod μ = Z a b * Z c d :=
    integral_prod_mul _ _
  have hRewrite (p : Ω × Ω) :
      W p.1 * W p.2 * (F true p.1 * F false p.2 + e * (F true p.2 * F false p.1)) *
          (G true p.1 * G false p.2 + e * (G true p.2 * G false p.1)) =
        (P true true false false p + e * P true false false true p) +
          (e * P false true true false p + P false false true true p) := by
    simp only [P, w, ContinuousMap.mul_apply]
    linear_combination
      (W p.1 * W p.2 * F true p.2 * F false p.1 * G true p.2 * G false p.1) * he
  simp_rw [hRewrite]
  have hleft : Integrable (fun p => P true true false false p + e * P true false false true p)
      (μ.prod μ) := (hP true true false false).add ((hP true false false true).const_mul e)
  have hright : Integrable (fun p => e * P false true true false p + P false false true true p)
      (μ.prod μ) := ((hP false true true false).const_mul e).add (hP false false true true)
  rw [integral_add hleft hright,
    integral_add (hP true true false false) ((hP true false false true).const_mul e),
    integral_add ((hP false true true false).const_mul e) (hP false false true true),
    integral_const_mul, integral_const_mul, hint, hint, hint, hint]
  ring

section CutoffCovariance

open Mettapedia.ProbabilityTheory.CutoffAvoidance (bernoulliFisher)
open _root_.ProbabilityTheory (covariance)

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [SecondCountableTopology Ω]

/-- In the original product law, the absolute difference of two cutoff
values costs at most twice the variance of the sampled binary label. -/
theorem integral_cutoffDiff_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : C(Ω, ℝ)) (hG : ∀ u, G u ∈ Set.Icc (0 : ℝ) 1) :
    let p := ∫ u, G u ∂μ
    (∫ z, |G z.1 - G z.2| ∂μ.prod μ) ≤ 2 * p * (1 - p) := by
  intro p
  have hg := integrable_continuous_fun μ G.continuous
  have hc : Integrable (fun u => 1 - G u) μ := (integrable_const _).sub hg
  have hcomp : (∫ u, (1 - G u) ∂μ) = 1 - p := by
    rw [integral_sub (integrable_const _) hg]
    simp [p]
  calc
    _ ≤ ∫ z : Ω × Ω, G z.1 * (1 - G z.2) + (1 - G z.1) * G z.2 ∂μ.prod μ := by
      apply integral_mono (integrable_continuous_fun _ (by fun_prop))
        ((hg.mul_prod hc).add (hc.mul_prod hg))
      intro z
      change |G z.1 - G z.2| ≤ G z.1 * (1 - G z.2) + (1 - G z.1) * G z.2
      have h₁ := mul_nonneg (hG z.1).1 (sub_nonneg.mpr (hG z.2).2)
      have h₂ := mul_nonneg (sub_nonneg.mpr (hG z.1).2) (hG z.2).1
      exact abs_le.mpr ⟨by nlinarith only [h₁], by nlinarith only [h₂]⟩
    _ = _ := by
      rw [integral_add (hg.mul_prod hc) (hc.mul_prod hg),
        integral_prod_mul (μ := μ) (ν := μ) G (fun u : Ω => 1 - G u),
        integral_prod_mul (μ := μ) (ν := μ) (fun u : Ω => 1 - G u) G, hcomp]
      change p * (1 - p) + (1 - p) * p = _
      ring

/-- An exact switching estimate with the cutoff difference inside the
connected mass pays the variance divisor of the next binary observation.
Here `join` is the conditional probability of a connection for the
replica pair. Degenerate label masses contribute zero. -/
theorem cutoffCovariance_fisher_le_connected (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G S : C(Ω, ℝ)) (hG : ∀ u, G u ∈ Set.Icc (0 : ℝ) 1)
    (join : Ω × Ω → ℝ) (hj : Measurable join) (hjoin : ∀ z, join z ∈ Set.Icc (0 : ℝ) 1)
    {L : ℝ}
    (hswitch : |covariance (fun u => G u) (fun u => S u) μ| ≤
      L * ∫ z, |G z.1 - G z.2| * join z ∂μ.prod μ) :
    bernoulliFisher (∫ u, G u ∂μ) (covariance (fun u => G u) (fun u => S u) μ) ≤
      2 * L^2 * ∫ z, |G z.1 - G z.2| * join z ∂μ.prod μ := by
  let ν := μ.prod μ
  let p := ∫ u, G u ∂μ
  let F (z : Ω × Ω) := |G z.1 - G z.2|
  let A := ∫ z, F z * join z ∂ν
  have hF : Integrable F ν := integrable_continuous_fun ν (by unfold F; fun_prop)
  have hI : Integrable (fun z => F z * join z) ν := by
    apply hF.mono' (hF.aestronglyMeasurable.mul hj.aestronglyMeasurable)
    exact ae_of_all _ fun z => by
      change ‖F z * join z‖ ≤ F z
      have hFz : 0 ≤ F z := abs_nonneg _
      rw [Real.norm_of_nonneg (mul_nonneg hFz (hjoin z).1)]
      exact mul_le_of_le_one_right hFz (hjoin z).2
  have hA : 0 ≤ A := integral_nonneg (fun z => mul_nonneg (abs_nonneg _) (hjoin z).1)
  have hB : A ≤ 2 * (p * (1 - p)) := by
    have h := integral_mono hI hF (fun z => mul_le_of_le_one_right (abs_nonneg _) (hjoin z).2)
    exact h.trans ((integral_cutoffDiff_le μ G hG).trans_eq (by ring))
  let c := covariance (fun u => G u) (fun u => S u) μ
  change c^2/(p*(1-p)) ≤ 2 * L^2 * A
  by_cases hp : p * (1 - p) = 0
  · rw [hp, div_zero]
    positivity
  have hp' : 0 < p * (1 - p) := lt_of_le_of_ne (by linarith only [hA, hB]) (Ne.symm hp)
  apply (div_le_iff₀ hp').mpr
  have hsq : c^2 ≤ (L * A)^2 := by
    rw [← sq_abs c]
    exact pow_le_pow_left₀ (abs_nonneg c) hswitch 2
  calc
    _ ≤ (L * A)^2 := hsq
    _ = L^2 * A * A := by ring
    _ ≤ L^2 * A * (2 * (p * (1 - p))) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _ := by ring

/-- Two independent draws conditional on the same cutoff labels recover
the original one-copy law after averaging those labels. The integrands use
the literal label probabilities, including at a zero label mass. -/
theorem sharedLabelPair_integral_fst {ι : Type*} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J : Finset ι) (w : ι → C(Ω, ℝ)) (F : Ω → ℝ) (hF : Integrable F μ)
    (hw : ∀ i ∈ J, ∀ u, 0 ≤ w i u) (hs : ∀ u, ∑ i ∈ J, w i u = 1) :
    (∑ i ∈ J, ∫ z,
      (w i z.1 * w i z.2 * F z.1) / (∫ u, w i u ∂μ) ∂μ.prod μ) =
      ∫ u, F u ∂μ := by
  have hterm (i : ι) (hi : i ∈ J) :
      (∫ z, (w i z.1 * w i z.2 * F z.1) / (∫ u, w i u ∂μ) ∂μ.prod μ) =
        ∫ u, w i u * F u ∂μ := by
    simp_rw [show ∀ z : Ω × Ω, w i z.1 * w i z.2 * F z.1 = (w i z.1 * F z.1) * w i z.2 by
      intro z; ring]
    rw [integral_div, integral_prod_mul (μ := μ) (ν := μ) (fun u => w i u * F u) (w i)]
    by_cases hz : (∫ u, w i u ∂μ) = 0
    · have hzero := (integral_eq_zero_iff_of_nonneg (hw i hi)
        (integrable_continuous_fun μ (w i).continuous)).mp hz
      have hmul : (∫ u, w i u * F u ∂μ) = 0 := by
        calc
          _ = ∫ _u : Ω, (0 : ℝ) ∂μ := by
            apply integral_congr_ae
            filter_upwards [hzero] with u hu
            simp only [hu, Pi.zero_apply, zero_mul]
          _ = 0 := integral_zero Ω ℝ
      simp [hz, hmul]
    · exact mul_div_cancel_right₀ _ hz
  have hI (i : ι) (hi : i ∈ J) : Integrable (fun u => w i u * F u) μ := by
    apply hF.norm.mono' ((w i).continuous.measurable.aestronglyMeasurable.mul hF.aestronglyMeasurable)
    exact ae_of_all _ fun u => by
      have hle : w i u ≤ 1 := (single_le_sum (fun k hk => hw k hk u) hi).trans_eq (hs u)
      change ‖w i u * F u‖ ≤ ‖F u‖
      rw [norm_mul, Real.norm_of_nonneg (hw i hi u)]
      exact mul_le_of_le_one_left (norm_nonneg _) hle
  rw [sum_congr rfl hterm, ← integral_finsetSum J hI]
  simp_rw [← sum_mul, hs, one_mul]

end CutoffCovariance

section ObservedSource

open WilsonBlockElimination (normalizedLaw integral_normalizedLaw expectation partition_pos)

variable {Ω Y : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- When the full energy tilt is visible in the observation, its squared
likelihood moment uses the original normalizers at zero, once, and twice
the source strength. Hidden variables can be integrated first. -/
theorem observed_source_likelihood_sq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : C(Ω, ℝ)) (hW : ∀ u, 0 < W u) (observe : C(Ω, Y)) (energy : C(Y, ℝ)) (t : ℝ) :
    let Z (s : ℝ) := ∫ u, W u * Real.exp (s * energy (observe u)) ∂μ
    (∫ y, (Z 0 * Real.exp (t * energy y) / Z t)^2 ∂(normalizedLaw μ W).map observe) =
      Z 0 * Z (2 * t) / (Z t)^2 := by
  intro Z
  let F : C(Y, ℝ) := ⟨fun y => (Z 0 * Real.exp (t * energy y) / Z t)^2, by fun_prop⟩
  let Wt : C(Ω, ℝ) := ⟨fun u => W u * Real.exp (t * energy (observe u)), by fun_prop⟩
  have h0 : Z 0 = ∫ u, W u ∂μ := by simp [Z]
  have h0pos : 0 < Z 0 := h0.symm ▸ partition_pos μ W hW
  have htpos : 0 < Z t := partition_pos μ Wt (fun u => mul_pos (hW u) (Real.exp_pos _))
  have hexp (y : Y) : Real.exp (t * energy y)^2 = Real.exp ((2 * t) * energy y) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  change (∫ y, F y ∂(normalizedLaw μ W).map observe) = _
  rw [integral_map observe.continuous.measurable.aemeasurable F.continuous.aestronglyMeasurable]
  change (∫ u, (F.comp observe) u ∂normalizedLaw μ W) = _
  rw [integral_normalizedLaw μ W hW]
  unfold expectation
  rw [← h0]
  have hpoint (u : Ω) : W u * (F.comp observe) u =
      ((Z 0)^2 / (Z t)^2) * (W u * Real.exp ((2*t) * energy (observe u))) := by
    change W u * ((Z 0 * Real.exp (t * energy (observe u))) / Z t)^2 = _
    rw [div_pow, mul_pow, hexp]
    ring
  simp_rw [hpoint]
  rw [integral_const_mul]
  change ((Z 0)^2 / (Z t)^2 * Z (2*t)) / Z 0 = _
  field_simp [h0pos.ne', htpos.ne']

end ObservedSource

/-- The moving minimum of a quadratic whose curvature changes by a positive
amount has a strictly positive cost in the squared likelihood moment. -/
theorem quadratic_likelihood_mean_debit {h v f : ℝ} (hh : 2*v < h)
    (hv : 0 < v) (hf : f ≠ 0) :
    let debit := f^2/4 * ((h-2*v)⁻¹ + h⁻¹ - 2*(h-v)⁻¹)
    debit = f^2*v^2 / (2*h*(h-v)*(h-2*v)) ∧ 0 < debit := by
  intro debit
  have h0 : 0 < h := by linarith
  have h1 : 0 < h-v := by linarith
  have h2 : 0 < h-2*v := by linarith
  have he : debit = f^2*v^2 / (2*h*(h-v)*(h-2*v)) := by
    dsimp only [debit]
    field_simp [h0.ne', h1.ne', h2.ne']
    ring
  have hf2 : 0 < f^2 := by simpa only [sq_abs] using sq_pos_of_pos (abs_pos.mpr hf)
  exact ⟨he, he.symm ▸ div_pos (mul_pos hf2 (sq_pos_of_pos hv)) (by positivity)⟩

/-- A path that visits each forced window at most once spends the product
of its window bounds. The row sum counts the next window, so the estimate
does not require a separate ordering count. -/
theorem window_path_budget_le_prod {ι : Type*} [DecidableEq ι]
    (Z : Finset ι → ι → ℝ) (w : ι → ι → ℝ) (d B : ι → ℝ)
    (hw : ∀ i k, 0 ≤ w i k) (hd : ∀ i, 1 ≤ d i) (hB : ∀ i, 0 ≤ B i)
    (hrow : ∀ S i, i ∉ S → ∑ k ∈ S, w i k ≤ B i)
    (hstep : ∀ S i, i ∈ S → Z S i ≤ d i * (1 + ∑ k ∈ S.erase i, w i k * Z (S.erase i) k))
    (S : Finset ι) (i : ι) (hi : i ∈ S) :
    Z S i ≤ ∏ k ∈ S, (d k * (1 + B k)) := by
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    let b := ∏ k ∈ S.erase i, (d k * (1 + B k))
    have hb : 1 ≤ b := by
      apply Finset.one_le_prod
      intro k _
      exact one_le_mul_of_one_le_of_one_le (hd k) (by linarith only [hB k])
    have hsum : (∑ k ∈ S.erase i, w i k * Z (S.erase i) k) ≤ B i * b := by
      calc
        _ ≤ ∑ k ∈ S.erase i, w i k * b := by
          exact sum_le_sum (fun k hk =>
            mul_le_mul_of_nonneg_left (ih (S.erase i) (erase_ssubset hi) k hk) (hw i k))
        _ = (∑ k ∈ S.erase i, w i k) * b := (sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (hrow _ _ (notMem_erase i S)) (zero_le_one.trans hb)
    calc
      _ ≤ d i * (1 + ∑ k ∈ S.erase i, w i k * Z (S.erase i) k) := hstep S i hi
      _ ≤ d i * ((1 + B i) * b) := by
        exact mul_le_mul_of_nonneg_left (by nlinarith only [hb, hsum]) (zero_le_one.trans (hd i))
      _ = _ := by
        rw [← mul_assoc, mul_comm, ← prod_erase_mul S (fun k => d k * (1 + B k)) hi]

section Reset

variable {n : ℕ}

/-- The complete winding-energy debit computed with the given window
held and a fixed field on its complement. -/
def windowResetDebit (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (A S : Finset (Link 4 (doubleIndex n))) (U B C : Field (doubleIndex n)) : ℝ :=
  integerEnergy j T (pin A U B) - integerEnergy j T (pin S C (pin A U B))

/-- Erasing the two indicated sets admits a separated approximation to
the exact complete energy debit. The two exterior fields can be rough,
and the error uses only the reset-link count and the window width. -/
theorem abs_reset_debit_sub_windows_le (n j : ℕ)
    (T : Finset (Plaquette 4 (doubleIndex n)))
    (A₁ A₂ S₁ S₂ : Finset (Link 4 (doubleIndex n)))
    (hA : Disjoint A₁ A₂) (h₁ : S₁ ⊆ A₁)
    {R : ℝ} (hR : 2 < R)
    (hsep₁ : ∀ e ∈ S₁, ∀ f ∉ A₁, R ≤ dist e f)
    (hsep₂ : ∀ e ∈ S₂, ∀ f ∉ A₂, R ≤ dist e f)
    (U B C : Field (doubleIndex n)) :
    |(integerEnergy j T U - integerEnergy j T (pin (S₁ ∪ S₂) C U)) -
      (windowResetDebit j T A₁ S₁ U B C + windowResetDebit j T A₂ S₂ U B C)| ≤
      24 * WilsonKineticResponse.pairResponseBudget 1 * (S₁.card + S₂.card : ℝ) *
        Real.exp (-(WilsonKineticReference.factorDecayRate / 1024) * R) := by
  let U₁ := pin S₁ C U
  let U₁₂ := pin (S₁ ∪ S₂) C U
  have h₁' := mixed_source_delta_le_of_separated_exterior n j T S₁ A₁ᶜ hR
    (fun e he f hf => hsep₁ e he f (mem_compl.mp hf))
    U U₁ (pin A₁ U B) (pin S₁ C (pin A₁ U B))
    (fun e he => by simp [U₁, pin, he]) (fun e he => by simp [pin, he])
    (fun e he => by simp [pin, show e ∈ A₁ by simpa using he])
    (fun e he => by simp [U₁, pin, show e ∈ A₁ by simpa using he])
  have hlocal (e : Link 4 (doubleIndex n)) (he : e ∈ A₂) : U₁ e = U e := by
    have hs : e ∉ S₁ := fun hh => (Finset.disjoint_left.mp hA (h₁ hh) he).elim
    simp [U₁, pin, hs]
  have h₂' := mixed_source_delta_le_of_separated_exterior n j T S₂ A₂ᶜ hR
    (fun e he f hf => hsep₂ e he f (mem_compl.mp hf))
    U₁ U₁₂ (pin A₂ U B) (pin S₂ C (pin A₂ U B))
    (fun e he => by simp [U₁, U₁₂, pin, he])
    (fun e he => by simp [pin, he])
    (fun e he => by
      have ha : e ∈ A₂ := by simpa using he
      simpa [pin, ha] using hlocal e ha)
    (fun e he => by
      have ha : e ∈ A₂ := by simpa using he
      have hs : e ∉ S₁ := fun hh => (Finset.disjoint_left.mp hA (h₁ hh) ha).elim
      simp [U₁₂, pin, ha, hs])
  calc
    _ = |((integerEnergy j T U - integerEnergy j T U₁) - windowResetDebit j T A₁ S₁ U B C) +
        ((integerEnergy j T U₁ - integerEnergy j T U₁₂) -
          windowResetDebit j T A₂ S₂ U B C)| := by
      congr 1
      dsimp only [U₁₂]
      ring
    _ ≤ _ := (abs_add_le _ _).trans ((add_le_add h₁' h₂').trans_eq (by ring))

end Reset

end Mettapedia.QuantumTheory.YangMills.WilsonSeparatedSourcePressure
