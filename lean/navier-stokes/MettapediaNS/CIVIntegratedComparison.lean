import MettapediaNS.CIVSpaceTimeEnergy
import Mathlib.Analysis.ODE.Gronwall

/-!
# Integrated comparison for the actual partial-diffusion equation

The compatible time representative and the spatial cubic estimate give
one integrated inequality on every forward interval. Its coefficient
and error region are independent of the spatial smoothing radius. The
error is the genuine transport commutator, whose cylinder convergence is
proved in `CIVSpaceTimeSmoothing`.

This is part of Constantin--Ignatova--Vicol, arXiv:2609.20803v2,
Lemma 3.3. The scalar bound is a hypothesis of that comparison; it is
not an original-data estimate for arbitrary Navier--Stokes solutions.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVIntegratedComparison

open Set Filter Function MeasureTheory ContinuousLinearMap Metric
open CIVPartialDiffusion CIVTransportCommutator CIVMollifier CIVGrowingBarrier
open CIVWeakTimeEquation CIVSpaceTimeEnergy CIVComparisonTrace
open scoped Topology ContDiff Convolution NNReal

private theorem continuous_integral_gronwall {e : ℝ → ℝ} {s b c B₀ : ℝ}
    (hsb : s ≤ b) (hc : 0 ≤ c) (hB₀ : 0 ≤ B₀)
    (he : ContinuousOn e (Icc s b)) (he0 : ∀ t ∈ Icc s b, 0 ≤ e t)
    (hbound : ∀ t ∈ Icc s b, e t ≤ B₀ + c * ∫ u in s..t, e u) :
    ∀ t ∈ Icc s b, e t ≤ B₀ * Real.exp (c * (t - s)) := by
  let Y := fun t => B₀ + c * ∫ u in s..t, e u
  have hpc : ContinuousOn (fun t => ∫ u in s..t, e u) (Icc s b) := by
    have hi : IntegrableOn e (uIcc s b) := by
      simpa only [uIcc_of_le hsb] using he.integrableOn_Icc
    simpa only [uIcc_of_le hsb] using intervalIntegral.continuousOn_primitive_interval hi
  have hYc : ContinuousOn Y (Icc s b) :=
    continuousOn_const.add (continuousOn_const.mul hpc)
  have hY0 (t : ℝ) (ht : t ∈ Icc s b) : 0 ≤ Y t := (he0 t ht).trans (hbound t ht)
  have hYd (t : ℝ) (ht : t ∈ Ico s b) :
      HasDerivWithinAt Y (c * e t) (Ici t) t := by
    have htt : t ∈ Icc s b := Ico_subset_Icc_self ht
    have : Fact (t ∈ Icc s b) := ⟨htt⟩
    have hi : IntervalIntegrable e volume s t :=
      (he.mono (uIcc_subset_Icc (left_mem_Icc.mpr hsb) htt)).intervalIntegrable
    have hp : HasDerivWithinAt (fun r => ∫ u in s..r, e u) (e t) (Icc s b) t :=
      intervalIntegral.integral_hasDerivWithinAt_right hi
        (he.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (he t htt)
    have hpr := hp.mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
    exact (hpr.const_mul c).const_add B₀
  have hinit : ‖Y s‖ ≤ B₀ := by simp [Y, Real.norm_eq_abs, abs_of_nonneg hB₀]
  have hderivBound : ∀ t ∈ Ico s b, ‖c * e t‖ ≤ c * ‖Y t‖ + 0 := by
    intro t ht
    have htt := Ico_subset_Icc_self ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc (he0 t htt)),
      Real.norm_eq_abs, abs_of_nonneg (hY0 t htt), add_zero]
    exact mul_le_mul_of_nonneg_left (hbound t htt) hc
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le hYc hYd hinit hderivBound
  intro t ht
  calc
    e t ≤ Y t := hbound t ht
    _ ≤ ‖Y t‖ := by simpa only [Real.norm_eq_abs] using le_abs_self (Y t)
    _ ≤ B₀ * Real.exp (c * (t - s)) := by simpa only [gronwallBound_ε0] using hG t ht

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Uniform compact support turns the continuous compatible field into
a continuous cubic comparison energy. -/
theorem continuousOn_cubic_excess {F : ℝ → E → ℝ} {s b M U σ K : ℝ}
    (hF : ContinuousOn (uncurry F) (Icc s b ×ˢ univ))
    (hFb : ∀ u ∈ Icc s b, ∀ x, F u x ≤ U)
    (hM : 0 ≤ M) (hσ : 0 < σ) (hK : 0 ≤ K) :
    ContinuousOn (fun u => ∫ x,
      (max (F u x - (M + σ * (height x + K * (u - s)))) 0)^3 ∂μ) (Icc s b) := by
  let ψ : ℝ → E → ℝ := fun u x => M + σ * (height x + K * (u - s))
  let v := fun u x => max (F u x - ψ u x) 0
  have hψ : Continuous (uncurry ψ) := continuous_const.add
    (continuous_const.mul ((height_smooth.continuous.comp continuous_snd).add
      (continuous_const.mul (continuous_fst.sub continuous_const))))
  have hv : ContinuousOn (uncurry v) (Icc s b ×ˢ univ) :=
    (hF.sub hψ.continuousOn).sup continuousOn_const
  apply continuousOn_integral_of_compact_support
    (isCompact_closedBall (0 : E) (U / σ)) (hv.pow 3)
  intro u x hu hx
  have hsupport := excess_support_subset hM hσ hK hu.1 (hFb u hu) norm_le_height
  have hz : v u x = 0 := by
    by_contra hn
    exact hx (hsupport hn)
  change (v u x)^3 = 0
  rw [hz, zero_pow (by decide : 3 ≠ 0)]

/-- The actual squared commutator is integrable in time on every fixed
compact spatial region. Its uniform bound is derived from the kernel. -/
theorem commutator_square_intervalIntegrable
    {B : ℝ → E → E} {d q : ℝ → E → ℝ} {L : ℝ≥0} {D U ε : ℝ}
    (hε : 0 < ε) (hBm : Measurable (uncurry B)) (hdm : Measurable (uncurry d))
    (hqm : Measurable (uncurry q)) (hB : ∀ u, LipschitzWith L (B u))
    (hd : ∀ u, LocallyIntegrable (d u) μ) (hq : ∀ u, LocallyIntegrable (q u) μ)
    (hdb : ∀ u x, |d u x| ≤ D) (hqb : ∀ u x, |q u x| ≤ U)
    (hD : 0 ≤ D) (hU : 0 ≤ U) {S : Set E} (hS : IsCompact S) (s t : ℝ) :
    IntervalIntegrable (fun u => ∫ x in S,
      (transportCommutator (μ := μ) (B u) (d u) (kernel μ ε hε) (q u) x)^2 ∂μ)
      volume s t := by
  let R : ℝ → E → ℝ := fun u =>
    transportCommutator (μ := μ) (B u) (d u) (kernel μ ε hε) (q u)
  have hRm : StronglyMeasurable (uncurry R) :=
    CIVSpaceTimeSmoothing.stronglyMeasurable_commutator hBm hdm hqm
      (fun u => (hB u).continuous) hd hq hdb
      (bump ε hε).contDiff_normed (bump ε hε).hasCompactSupport_normed
  obtain ⟨A, hA, ha⟩ := exists_scaled_bounds (μ := μ)
  let Q := A * ((L : ℝ) + D) * U
  have hRb : ∀ u x, |R u x| ≤ Q := fun u x =>
    transportCommutator_bound (hB u) hD hA hU (hd u) (hdb u) (hq u) (hqb u)
      (bump ε hε).contDiff_normed (kernel_tsupport (μ := μ) ε hε).subset
      (fun x z => (ha ε hε x z).1) (fun x z => (ha ε hε x z).2) x
  have hJm : StronglyMeasurable (fun u => ∫ x in S, (R u x)^2 ∂μ) :=
    (hRm.pow 2).integral_prod_right
  have hJb (u : ℝ) : ‖∫ x in S, (R u x)^2 ∂μ‖ ≤ μ.real S * Q^2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    calc
      _ ≤ ∫ _ in S, Q^2 ∂μ := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
          (integrableOn_const (C := Q^2) hS.measure_ne_top)
        exact Eventually.of_forall fun x => by
          change (R u x)^2 ≤ Q^2
          rw [← sq_abs (R u x)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hRb u x) 2
      _ = _ := by rw [setIntegral_const, smul_eq_mul]
  apply intervalIntegrable_iff.mpr
  exact IntegrableOn.of_bound
    (lt_of_le_of_lt (measure_mono uIoc_subset_uIcc) isCompact_uIcc.measure_lt_top)
    hJm.aestronglyMeasurable.restrict (μ.real S * Q^2) (Eventually.of_forall hJb)

/-- The actual weak equation constructs one compatible representative
whose cubic excess satisfies the integrated spatial comparison. The
coefficient and commutator region do not depend on `ε`. -/
theorem weak_solution_has_integrated_comparison
    {n : ℕ} {V : Fin n → E} {a b δ ε : ℝ} (hab : a < b) (hδ : 0 < δ) (hε : 0 < ε)
    {B : ℝ → E → E} {d q : ℝ → E → ℝ} {L : ℝ≥0} {U P D : ℝ}
    (hweak : WeakSolutionOn (Ioo (a - δ) (b + δ)) V B d q μ)
    (hBm : Measurable (uncurry B)) (hdm : Measurable (uncurry d))
    (hqm : Measurable (uncurry q)) (hB : ∀ u, LipschitzWith L (B u))
    (hd : ∀ u, LocallyIntegrable (d u) μ) (hq : ∀ u, LocallyIntegrable (q u) μ)
    (hqd : ∀ u, LocallyIntegrable (fun y => q u y * d u y) μ)
    (hBb : ∀ u y, ‖B u y‖ ≤ P) (hdb : ∀ u y, |d u y| ≤ D)
    (hqb : ∀ u y, |q u y| ≤ U) (hD : 0 ≤ D) (hU : 0 ≤ U) :
    ∃ C A : ℝ≥0, ∃ F : ℝ → E → ℝ,
      (∀ x, LipschitzWith C (fun u => F u x)) ∧
      LipschitzOnWith (C + A) (uncurry F) (Icc a b ×ˢ univ) ∧
      (∀ᵐ u ∂volume.restrict (Icc a b), ∀ x,
        (q u ⋆[lsmul ℝ ℝ, μ] kernel μ ε hε) x = F u x) ∧
      ∀ M σ K s : ℝ, 0 ≤ M → 0 < σ → P + ∑ j, ‖V j‖^2 ≤ K → s ∈ Icc a b →
        let E₃ := fun u => ∫ x,
          (max (F u x - (M + σ * (height x + K * (u - s)))) 0)^3 ∂μ
        let J := fun u => ∫ x in closedBall (0 : E) (U / σ),
          (transportCommutator (μ := μ) (B u) (d u) (kernel μ ε hε) (q u) x)^2 ∂μ
        ContinuousOn E₃ (Icc s b) ∧ IntervalIntegrable J volume s b ∧
        (∀ t ∈ Icc s b, E₃ t ≤ E₃ s + (D + 3 * U / 2) * (∫ u in s..t, E₃ u) +
          (3 / 2 : ℝ) * (∫ u in s..t, J u)) ∧
        ∀ t ∈ Icc s b, E₃ t ≤ (E₃ s + (3 / 2 : ℝ) * (∫ u in s..b, J u)) *
          Real.exp ((D + 3 * U / 2) * (t - s)) := by
  obtain ⟨C, A, F, hFt, hFjoint, he, hinc⟩ :=
    weak_solution_has_integrated_cubic_identity hab hδ hε hweak hBm hdm hqm
      (fun u => (hB u).continuous) hq hqd hBb hdb hqb hU
  have hFb := representative_uniform_bound ε hε hab
    (fun x => (hFt x).continuous.continuousOn)
    (Eventually.of_forall fun u => Eventually.of_forall (hqb u)) he
  have heAll : ∀ᵐ u, u ∈ Icc a b → ∀ x,
      (q u ⋆[lsmul ℝ ℝ, μ] kernel μ ε hε) x = F u x :=
    (ae_restrict_iff' measurableSet_Icc).mp he
  refine ⟨C, A, F, hFt, hFjoint, he, ?_⟩
  intro M σ K s hM hσ hK hs
  let η := kernel μ ε hε
  let v := fun u x => max (F u x - (M + σ * (height x + K * (u - s)))) 0
  let E₃ := fun u => ∫ x, (v u x)^3 ∂μ
  let J := fun u => ∫ x in closedBall (0 : E) (U / σ),
    (transportCommutator (μ := μ) (B u) (d u) η (q u) x)^2 ∂μ
  let g := fun u x => partialLaplacian V (q u ⋆[lsmul ℝ ℝ, μ] η) x -
    smoothedTransport (μ := μ) (B u) (d u) η (q u) x - σ * K
  have hP : 0 ≤ P := (norm_nonneg (B 0 0)).trans (hBb 0 0)
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  have hJsub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs.1
  have hEc : ContinuousOn E₃ (Icc s b) := continuousOn_cubic_excess
    (hFjoint.continuousOn.mono (Set.prod_mono hJsub (subset_refl _)))
    (fun u hu x => (le_abs_self _).trans (hFb u (hJsub hu) x)) hM hσ hK0
  have hJi (t : ℝ) : IntervalIntegrable J volume s t :=
    commutator_square_intervalIntegrable hε hBm hdm hqm hB hd hq hdb hqb hD hU
      (isCompact_closedBall _ _) s t
  have hineq : ∀ t ∈ Icc s b,
      E₃ t ≤ E₃ s + (D + 3 * U / 2) * (∫ u in s..t, E₃ u) +
        (3 / 2 : ℝ) * (∫ u in s..t, J u) := by
    intro t ht
    have hEi : IntervalIntegrable E₃ volume s t :=
      (hEc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hid := hinc M σ K s t hM hσ hK0 hs (hJsub ht) ht.1
    have hpoint : (fun u => ∫ x, 3 * (v u x)^2 * g u x ∂μ) ≤ᵐ[volume.restrict (Icc s t)]
        (fun u => (D + 3 * U / 2) * E₃ u + (3 / 2 : ℝ) * J u) := by
      filter_upwards [ae_restrict_of_ae heAll, ae_restrict_mem measurableSet_Icc] with u heq hu
      have huab : u ∈ Icc a b := ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
      specialize heq huab
      have hdu := hweak.divergence u (show u ∈ Ioo (a - δ) (b + δ) from
        ⟨by linarith [huab.1], by linarith [huab.2]⟩)
      let w := fun x => (q u ⋆[lsmul ℝ ℝ, μ] η) x -
        (M + σ * (height x + K * (u - s)))
      have hsp := CIVMollifiedEnergy.mollified_cubic_energy_le V (hB u) (hBb u)
        (hd u) (hdb u) hD hdu (hq u) (hqb u) hU hM hσ hK hu.1 hε
      have hdiff : 0 ≤ 6 * (∫ x, ∑ j, max (w x) 0 * (directional (V j) w x)^2 ∂μ) :=
        mul_nonneg (by norm_num) (integral_nonneg fun x =>
          Finset.sum_nonneg fun j _ => mul_nonneg (le_max_right _ _) (sq_nonneg _))
      have hdrop := le_trans (le_add_of_nonneg_right hdiff) hsp
      simpa only [E₃, J, v, w, g, η, heq] using hdrop
    have hm := intervalIntegral.integral_mono_ae_restrict ht.1 hid.1
      ((hEi.const_mul (D + 3 * U / 2)).add ((hJi t).const_mul (3 / 2 : ℝ))) hpoint
    rw [intervalIntegral.integral_add (hEi.const_mul _) ((hJi t).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
    have hbalance : E₃ t - E₃ s = ∫ u in s..t, ∫ x, 3 * (v u x)^2 * g u x ∂μ := hid.2
    rw [← hbalance] at hm
    linarith
  refine ⟨hEc, hJi b, hineq, ?_⟩
  have hE0 (t : ℝ) : 0 ≤ E₃ t := integral_nonneg fun x => pow_nonneg (le_max_right _ _) 3
  have hJ0 (t : ℝ) : 0 ≤ J t := integral_nonneg fun x => sq_nonneg _
  have hB₀ : 0 ≤ E₃ s + (3 / 2 : ℝ) * (∫ u in s..b, J u) :=
    add_nonneg (hE0 s) (mul_nonneg (by norm_num)
      (intervalIntegral.integral_nonneg hs.2 (fun u _ => hJ0 u)))
  apply continuous_integral_gronwall hs.2 (by positivity) hB₀ hEc (fun t _ => hE0 t)
  intro t ht
  have hj := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall hJ0) (hJi b)
  linarith [hineq t ht]

end Mettapedia.FluidDynamics.NavierStokes.CIVIntegratedComparison
