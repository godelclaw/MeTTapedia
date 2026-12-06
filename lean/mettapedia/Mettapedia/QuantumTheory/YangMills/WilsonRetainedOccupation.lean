/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonSecondGeneratedSources
import Mettapedia.QuantumTheory.YangMills.WilsonFieldPartition
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Occupation bounds with retained curvature

A conditional probability with a local retained-curvature debit also has
the bound one. Interpolating the two bounds lets the actual retained
Wilson source pay the debit at a smaller rate. The instances use the
first, second and third normalized averaged Wilson marginals.
-/

noncomputable section
set_option autoImplicit false

open Finset MeasureTheory

namespace Mettapedia.QuantumTheory.YangMills.WilsonRetainedOccupation

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedBlock
open WilsonBlockElimination
open WilsonAveragedSmallLarge (energyWitnessCost energyWitnessCost_pos)
open SU2WilsonAssembly.ScaleTwo (plaquetteAction plaquetteAction_apply)
open WilsonGeneratedSourceEntry (density density_pos wilsonRate entropy)
open WilsonSecondGeneratedSources (secondWilsonRate secondWilsonRate_pos secondEntropy secondEntropy_pos)

private theorem integral_le_of_local_debit (n : ℕ) (μ : Measure (Field n))
    [IsProbabilityMeasure μ] (f : Field n → ℝ) (w : Plaquette 4 n → ℝ)
    {β u H k α : ℝ} (hu : 0 < u) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ q, 0 ≤ w q) (hcap : ∀ q, α * w q ≤ u)
    (hf : Integrable f μ) (hf1 : ∀ V, f V ≤ 1)
    (hfexp : ∀ V, f V ≤ Real.exp (k + β * ∑ q, w q * plaquetteAction q V))
    (hsource : ∀ a : Plaquette 4 n → ℝ, (∀ q, 0 ≤ a q) → (∀ q, a q ≤ 1) →
      (∫ V, Real.exp (u * β * ∑ q, a q * plaquetteAction q V) ∂μ)
        ≤ Real.exp (H * ∑ q, a q)) :
    (∫ V, f V ∂μ) ≤ Real.exp (α * k + H * ∑ q, α * w q / u) := by
  let a : Plaquette 4 n → ℝ := fun q => α * w q / u
  have ha0 (q : Plaquette 4 n) : 0 ≤ a q := div_nonneg (mul_nonneg hα.1 (hw q)) hu.le
  have ha1 (q : Plaquette 4 n) : a q ≤ 1 := (div_le_iff₀ hu).mpr (by simpa using hcap q)
  let g : Field n → ℝ := fun V => Real.exp (u * β * ∑ q, a q * plaquetteAction q V)
  have hg : Integrable g μ :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (by dsimp [g]; fun_prop)
  have hpoint (V : Field n) : f V ≤ Real.exp (α * k) * g V := by
    have he : Real.exp (α * k) * g V =
        Real.exp (α * (k + β * ∑ q, w q * plaquetteAction q V)) := by
      change Real.exp (α * k) * Real.exp (u * β * ∑ q, a q * plaquetteAction q V) = _
      rw [← Real.exp_add, mul_add]
      congr 2
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      dsimp [a]
      field_simp
    rw [he]
    by_cases hz : 0 ≤ k + β * ∑ q, w q * plaquetteAction q V
    · exact (hf1 V).trans (Real.one_le_exp (mul_nonneg hα.1 hz))
    · have hx : k + β * ∑ q, w q * plaquetteAction q V ≤ 0 := (lt_of_not_ge hz).le
      exact (hfexp V).trans (Real.exp_le_exp.mpr (by
        simpa only [one_mul] using mul_le_mul_of_nonpos_right hα.2 hx))
  calc
    _ ≤ ∫ V, Real.exp (α * k) * g V ∂μ := integral_mono hf (hg.const_mul _) hpoint
    _ ≤ Real.exp (α * k) * Real.exp (H * ∑ q, a q) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hsource a ha0 ha1) (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm

/-- The curvature debit is paid under the exact second retained law with
both normalized kernels. The tested function can be the conditional
occupation probability of a specified root set. -/
theorem secondLaw_integral_le_of_local_debit (n : ℕ) {β s u k α : ℝ}
    (hβ : 0 < β) (hs : 4 * β ≤ s) (hu : 4 * β ≤ u)
    (f : Field n → ℝ) (w : Plaquette 4 n → ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ q, 0 ≤ w q) (hcap : ∀ q, α * w q ≤ secondWilsonRate)
    (hf : Integrable f (coarseLaw n u (density n β s))) (hf1 : ∀ V, f V ≤ 1)
    (hfexp : ∀ V, f V ≤ Real.exp (k + β * ∑ q, w q * plaquetteAction q V)) :
    (∫ V, f V ∂coarseLaw n u (density n β s)) ≤
      Real.exp (α * k + secondEntropy * ∑ q, α * w q / secondWilsonRate) := by
  let μ := coarseLaw n u (density n β s)
  let _ : IsProbabilityMeasure μ := WilsonBlockElimination.isProbabilityMeasure_normalizedLaw
    volume _ (coarseDensity_pos _ _ _ (density_pos n β s))
  exact integral_le_of_local_debit n μ f w WilsonSecondGeneratedSources.secondWilsonRate_pos
    hα hw hcap hf hf1 hfexp (WilsonSecondGeneratedSources.fractional_wilson_source n hβ hs hu)

/-- The same debit bound under the exact first retained law. -/
theorem firstLaw_integral_le_of_local_debit (n : ℕ) {β s k α : ℝ}
    (hβ : 0 < β) (hs : 4 * β ≤ s)
    (f : Field n → ℝ) (w : Plaquette 4 n → ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ q, 0 ≤ w q) (hcap : ∀ q, α * w q ≤ wilsonRate)
    (hf : Integrable f (coarseLaw n s (wilsonDensity n β))) (hf1 : ∀ V, f V ≤ 1)
    (hfexp : ∀ V, f V ≤ Real.exp (k + β * ∑ q, w q * plaquetteAction q V)) :
    (∫ V, f V ∂coarseLaw n s (wilsonDensity n β)) ≤
      Real.exp (α * k + entropy * ∑ q, α * w q / wilsonRate) := by
  let μ := coarseLaw n s (wilsonDensity n β)
  let _ : IsProbabilityMeasure μ := WilsonBlockElimination.isProbabilityMeasure_normalizedLaw
    volume _ (coarseDensity_pos _ _ _ (wilsonDensity_pos n β))
  have hr : 0 < wilsonRate := div_pos SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale_pos
    WilsonAveragedSmallLarge.energyWitnessCost_pos
  apply integral_le_of_local_debit n μ f w hr hα hw hcap hf hf1 hfexp
  intro a ha0 ha1
  have h := Mettapedia.ProbabilityTheory.FiniteExponentialSources.fractional_source μ
    univ (fun q V => wilsonRate * β * plaquetteAction q V) (fun _ => entropy) a
    (by intro q; fun_prop) ha0 ha1
    (fun T _ => CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (by fun_prop))
    (fun T _ => by
      have hT := WilsonAveragedSmallLarge.wilson_coarse_energy_source_le n hβ hs T
      simpa only [← mul_sum, sum_const, nsmul_eq_mul, mul_comm, wilsonRate, entropy,
        plaquetteAction_apply] using hT)
  have he (V : Field n) :
      (∑ q, a q * (wilsonRate * β * plaquetteAction q V)) =
        wilsonRate * β * ∑ q, a q * plaquetteAction q V := by
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    ring
  have hh : (∑ q, a q * entropy) = entropy * ∑ q, a q := by
    rw [← sum_mul, mul_comm]
  simpa only [he, hh] using h.2

/-- The two incoming normalized kernels, before the outgoing step. -/
def secondPrior (n : ℕ) (β s u : ℝ) : C(Field (doubleIndex n), ℝ) :=
  coarseDensity (doubleIndex n) u (WilsonGeneratedSourceEntry.density (doubleIndex n) β s)

lemma secondPrior_pos (n : ℕ) (β s u : ℝ) (U : Field (doubleIndex n)) : 0 < secondPrior n β s u U :=
  coarseDensity_pos _ _ _ (WilsonGeneratedSourceEntry.density_pos _ _ _) U

def thirdWilsonRate : ℝ := secondWilsonRate / energyWitnessCost

def thirdEntropy : ℝ := 1028 * secondEntropy + 32

lemma thirdWilsonRate_pos : 0 < thirdWilsonRate :=
  div_pos secondWilsonRate_pos energyWitnessCost_pos

/-- Selected plaquette sources under the actual third Wilson marginal. -/
theorem third_selected_source (n : ℕ) {β s u v : ℝ} (hβ : 0 < β)
    (hs : 4 * β ≤ s) (hu : 4 * β ≤ u) (hv : 4 * β ≤ v) (T : Finset (Plaquette 4 n)) :
    (∫ V, Real.exp (thirdWilsonRate * β * ∑ p ∈ T, plaquetteAction p V)
      ∂coarseLaw n v (secondPrior n β s u)) ≤ Real.exp (thirdEntropy * T.card) := by
  have hr : secondWilsonRate ≤ 1 := by
    norm_num [secondWilsonRate, WilsonGeneratedSourceEntry.wilsonRate, energyWitnessCost,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.thermalSourceScale]
  have h := WilsonAveragedSmallLarge.coarse_energy_source_le n hβ hv secondWilsonRate_pos.le
    hr secondEntropy_pos.le (secondPrior n β s u) (secondPrior_pos n β s u) (fun S => by
      simpa only [plaquetteAction_apply, fineLaw, coarseLaw, secondPrior] using
        WilsonSecondGeneratedSources.wilson_source (doubleIndex n) hβ hs hu S) T
  simpa only [thirdWilsonRate, thirdEntropy, plaquetteAction_apply] using h

/-- A simultaneous retained bad-plaquette pattern is paid under the
actual third marginal, with a threshold per plaquette. -/
theorem thirdLaw_plaquette_pattern_le (n : ℕ) {β s u v : ℝ} (hβ : 0 < β)
    (hs : 4 * β ≤ s) (hu : 4 * β ≤ u) (hv : 4 * β ≤ v)
    (T : Finset (Plaquette 4 n)) (threshold : Plaquette 4 n → ℝ) :
    (coarseLaw n v (secondPrior n β s u)).real
      {V | ∀ p ∈ T, threshold p ≤ plaquetteAction p V} ≤
      Real.exp (thirdEntropy * T.card - thirdWilsonRate * β * ∑ p ∈ T, threshold p) := by
  let μ := coarseLaw n v (secondPrior n β s u)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_normalizedLaw volume _
    (coarseDensity_pos _ _ _ (secondPrior_pos n β s u))
  let X : Field n → ℝ := fun V => ∑ p ∈ T, plaquetteAction p V
  have hi : Integrable (fun V => Real.exp ((thirdWilsonRate*β)*X V)) μ :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by unfold X; fun_prop)
  have hc := _root_.ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := μ) (X := X)
    (t := thirdWilsonRate * β) (∑ p ∈ T, threshold p) (mul_pos thirdWilsonRate_pos hβ).le hi
  have hm : _root_.ProbabilityTheory.mgf X μ (thirdWilsonRate*β) ≤
      Real.exp (thirdEntropy * T.card) := third_selected_source n hβ hs hu hv T
  have hsub : {V : Field n | ∀ p ∈ T, threshold p ≤ plaquetteAction p V} ⊆
      {V | (∑ p ∈ T, threshold p) ≤ X V} := fun V h => sum_le_sum h
  apply (measureReal_mono (μ := μ) hsub).trans
  apply (hc.trans (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le)).trans_eq
  rw [← Real.exp_add]
  congr 1
  ring

section LabelScores

open WilsonFieldPartition WilsonKineticResponse
open SU2WilsonCoordinates
open WilsonKineticReference (basedPlaquette continuous_basedPlaquette)
open Mettapedia.ProbabilityTheory.CutoffAvoidance

private theorem measurable_sectorFisher {n : ℕ} (θ : ℝ) (H : Tangent n) :
    Measurable (fun V : Field n => sectorFisher θ V H) := by
  have hg (x : Site 4 n) : Measurable (cellGood θ x) := (continuous_cellGood θ x).measurable
  have hD (x : Site 4 n) : Measurable (fun V : Field n =>
      deriv (fun t : ℝ => cellGood θ x (rotate V (t • H))) 0) := by
    let g (V : Field n) (t : ℝ) := cellGood θ x (rotate V (t • H))
    have hc : Continuous g.uncurry := by
      apply (continuous_cellGood θ x).comp
      apply continuous_pi
      intro l
      change Continuous (fun q : Field n × ℝ => expChart (q.2 • H l) * q.1 l)
      exact (continuous_expChart.comp (continuous_snd.smul continuous_const)).mul
        ((continuous_apply l).comp continuous_fst)
    have hm : Measurable (fun q : Field n × ℝ => deriv (g q.1) q.2) :=
      measurable_deriv_with_param (f := g) hc
    have hzero : Measurable (fun V : Field n => (V, (0 : ℝ))) :=
      measurable_id.prodMk measurable_const
    change Measurable ((fun q : Field n × ℝ => deriv (g q.1) q.2) ∘
      fun V : Field n => (V, (0 : ℝ)))
    exact hm.comp hzero
  have he : (fun V : Field n => sectorFisher θ V H) = fun V => ∑ x : Site 4 n,
      bernoulliFisher (cellGood θ x V) (deriv (fun t : ℝ => cellGood θ x (rotate V (t • H))) 0) :=
    funext fun V => (sectorFisher_eq_sum θ V H).2
  rw [he]
  exact Finset.measurable_sum _ fun x _ =>
    ((hD x).pow_const 2).div ((hg x).mul (measurable_const.sub (hg x)))

/-- A local occupation bound under a given measure pays the conditional
label score there, with the original sector masses kept in the average. -/
theorem integral_sectorFisher_le {n : ℕ} (μ : Measure (Field n)) [IsFiniteMeasure μ]
    {θ : ℝ} (hθ : 0 < θ) (H : Tangent n) (b : Plaquette 4 n → ℝ)
    (hb : ∀ p, μ.real {V | θ/2 < ‖WilsonKineticCompletion.chord (basedPlaquette V p.1 p)‖} ≤ b p) :
    Integrable (fun V => sectorFisher θ V H) μ ∧
    (∫ V, sectorFisher θ V H ∂μ) ≤
      (176400 / θ^2) * ∑ p : Plaquette 4 n, b p * ∑ i : Fin 4, ‖H (linkAt p i)‖^2 := by
  let B (p : Plaquette 4 n) : Set (Field n) :=
    {V | θ/2 < ‖WilsonKineticCompletion.chord (basedPlaquette V p.1 p)‖}
  let w (p : Plaquette 4 n) := ∑ i : Fin 4, ‖H (linkAt p i)‖^2
  let F (p : Plaquette 4 n) := (B p).indicator (fun _ => w p)
  have hm (p : Plaquette 4 n) : MeasurableSet (B p) :=
    measurableSet_lt measurable_const
      ((WilsonKineticCompletion.continuous_chord.comp (continuous_basedPlaquette p.1 p)).norm.measurable)
  have hi (p : Plaquette 4 n) : Integrable (F p) μ := (integrable_const _).indicator (hm p)
  have hG : Integrable (fun V => (176400/θ^2) * ∑ p : Plaquette 4 n, F p V) μ :=
    (integrable_finsetSum _ fun p _ => hi p).const_mul _
  have hnon (V : Field n) : 0 ≤ sectorFisher θ V H := by
    unfold sectorFisher
    exact sum_nonneg fun B _ => div_nonneg (sq_nonneg _) (sector_bounds θ B V).1
  have hdom (V : Field n) : sectorFisher θ V H ≤ (176400/θ^2) * ∑ p : Plaquette 4 n, F p V := by
    simpa only [F, B, Set.indicator, Set.mem_ofPred_eq, w] using sectorFisher_le hθ V H
  have hI : Integrable (fun V => sectorFisher θ V H) μ :=
    hG.mono' (measurable_sectorFisher θ H).aestronglyMeasurable
      (ae_of_all _ fun V => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hnon V)] using hdom V)
  refine ⟨hI, (integral_mono hI hG hdom).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun p _ => hi p)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro p _
  change (∫ V, (B p).indicator (fun _ => w p) V ∂μ) ≤ _
  rw [integral_indicator_const _ (hm p), smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hb p) (by unfold w; positivity)

/-- Uniform score bound for the original third normalized Wilson marginal.
Only the selected half-cutoff face event is used to pay each local term. -/
theorem thirdLaw_sectorFisher_le (n : ℕ) {β s u v θ : ℝ} (hβ : 0 < β)
    (hs : 4 * β ≤ s) (hu : 4 * β ≤ u) (hv : 4 * β ≤ v) (hθ : 0 < θ) (H : Tangent n) :
    let μ := coarseLaw n v (secondPrior n β s u)
    Integrable (fun V => sectorFisher θ V H) μ ∧
    (∫ V, sectorFisher θ V H ∂μ) ≤
      (1058400 / θ^2) * Real.exp (thirdEntropy - thirdWilsonRate * β * θ^2 / 8) *
        ∑ l : Link 4 n, ‖H l‖^2 := by
  let μ := coarseLaw n v (secondPrior n β s u)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_normalizedLaw volume _
    (coarseDensity_pos _ _ _ (secondPrior_pos n β s u))
  let C := Real.exp (thirdEntropy - thirdWilsonRate * β * θ^2 / 8)
  have he (p : Plaquette 4 n) :
      μ.real {V | θ/2 < ‖WilsonKineticCompletion.chord (basedPlaquette V p.1 p)‖} ≤ C := by
    have hsub : {V : Field n | θ/2 < ‖WilsonKineticCompletion.chord (basedPlaquette V p.1 p)‖} ⊆
        {V | ∀ q ∈ ({p} : Finset _), θ^2/8 ≤ plaquetteAction q V} := by
      intro V hV q hq
      rw [mem_singleton] at hq
      subst q
      change θ/2 < ‖WilsonKineticCompletion.chord (basedPlaquette V p.1 p)‖ at hV
      rw [basedPlaquette_at_base] at hV
      have h : ‖WilsonKineticCompletion.chord (holonomy
          (fun i => V (linkAt p i)))‖^2 = 2 * plaquetteAction p V := by
        rw [plaquetteAction_apply]
        exact WilsonAveragedSmallLarge.plaquetteChord_sq V p
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ θ/2) hV.le 2
      nlinarith only [h, hsq]
    refine (measureReal_mono (μ := μ) hsub).trans ?_
    simpa only [C, μ, Finset.card_singleton, Nat.cast_one, mul_one, Finset.sum_singleton, mul_div_assoc]
      using thirdLaw_plaquette_pattern_le n hβ hs hu hv {p} (fun _ => θ^2/8)
  obtain ⟨hI, hbound⟩ := integral_sectorFisher_le μ hθ H (fun _ => C) he
  refine ⟨hI, hbound.trans_eq ?_⟩
  rw [← mul_sum, SU2WilsonAveragedCurvature.sum_linkAt_total (fun l : Link 4 n => ‖H l‖^2)]
  dsimp only [C]
  ring

/-- An arbitrary positive fraction of the link mass can pay the label
score at the thermal radius with the stated volume-independent floor. -/
theorem thirdLaw_thermal_sectorFisher_le (n : ℕ) {β s u v p ε : ℝ} (hβ : 0 < β)
    (hs : 4 * β ≤ s) (hu : 4 * β ≤ u) (hv : 4 * β ≤ v) (hp : 1 ≤ p)
    (hε : 0 < ε) (hfloor : Real.log (1058400 * Real.exp thirdEntropy / ε) ≤
      thirdWilsonRate * p^2 / 8) (H : Tangent n) :
    (∫ V, sectorFisher (p / Real.sqrt β) V H ∂coarseLaw n v (secondPrior n β s u)) ≤
      ε * β * ∑ l : Link 4 n, ‖H l‖^2 := by
  have hr : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  obtain ⟨_, hb⟩ := thirdLaw_sectorFisher_le n (θ := p / Real.sqrt β) hβ hs hu hv
    (div_pos (zero_lt_one.trans_le hp) hr) H
  rw [div_pow, Real.sq_sqrt hβ.le] at hb
  have hp₂ : 1 ≤ p^2 := by nlinarith only [hp, sq_nonneg (p - 1)]
  have he : Real.exp (thirdEntropy - thirdWilsonRate * p^2 / 8) ≤ ε / 1058400 := by
    rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos _)]
    have h := Real.exp_le_exp.mpr hfloor
    rw [Real.exp_log (by positivity), div_le_iff₀ hε] at h
    linarith only [h, show (1058400:ℝ) * (ε / 1058400 *
      Real.exp (thirdWilsonRate * p^2 / 8)) = Real.exp (thirdWilsonRate * p^2 / 8) * ε by ring]
  have hscale : thirdWilsonRate * β * (p^2 / β) / 8 = thirdWilsonRate * p^2 / 8 := by
    field_simp
  rw [hscale, div_div_eq_mul_div] at hb
  apply hb.trans
  have hcoeff : (1058400 : ℝ) * β / p^2 ≤ 1058400 * β := by
    rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one hp₂)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp₂
      (show 0 ≤ (1058400 : ℝ) * β by positivity)
  calc
    _ ≤ (1058400 * β) * (ε / 1058400) * ∑ l : Link 4 n, ‖H l‖^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul hcoeff he (Real.exp_pos _).le (by positivity))
        (by positivity)
    _ = _ := by ring

end LabelScores

/-- The third retained source charges the mass of fractional plaquette
weights. The three kernel widths can differ. -/
theorem third_fractional_source (n : ℕ) {β s u v : ℝ} (hβ : 0 < β)
    (hs : 4 * β ≤ s) (hu : 4 * β ≤ u) (hv : 4 * β ≤ v) (w : Plaquette 4 n → ℝ)
    (hw0 : ∀ p, 0 ≤ w p) (hw1 : ∀ p, w p ≤ 1) :
    (∫ V, Real.exp (thirdWilsonRate * β * ∑ p, w p * plaquetteAction p V)
      ∂coarseLaw n v (secondPrior n β s u)) ≤ Real.exp (thirdEntropy * ∑ p, w p) := by
  let μ := coarseLaw n v (secondPrior n β s u)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_normalizedLaw volume _
    (coarseDensity_pos _ _ _ (secondPrior_pos n β s u))
  have h := Mettapedia.ProbabilityTheory.FiniteExponentialSources.fractional_source μ
    univ (fun p V => thirdWilsonRate * β * plaquetteAction p V) (fun _ => thirdEntropy) w
    (by intro p; fun_prop) hw0 hw1
    (fun T _ => CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop))
    (fun T _ => by
      simpa only [← mul_sum, sum_const, nsmul_eq_mul, mul_comm] using third_selected_source n hβ hs hu hv T)
  have he (V : Field n) :
      (∑ p, w p * (thirdWilsonRate * β * plaquetteAction p V)) =
        thirdWilsonRate * β * ∑ p, w p * plaquetteAction p V := by
    rw [mul_sum]
    exact sum_congr rfl fun p _ => by ring
  have hf : (∑ p, w p * thirdEntropy) = thirdEntropy * ∑ p, w p := by
    rw [mul_sum]
    exact sum_congr rfl fun p _ => mul_comm _ _
  simpa only [μ, he, hf] using h.2

/-- Integrating a conditional occupation bound pays its actual curvature
debit under the generated outgoing law. The local load has a pointwise
rate cap and the result charges its sum. -/
theorem thirdLaw_integral_le_of_local_debit (n : ℕ) {β s u v k α : ℝ}
    (hβ : 0 < β) (hs : 4 * β ≤ s) (hu : 4 * β ≤ u) (hv : 4 * β ≤ v)
    (f : Field n → ℝ) (w : Plaquette 4 n → ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ p, 0 ≤ w p) (hcap : ∀ p, α * w p ≤ thirdWilsonRate)
    (hf : Integrable f (coarseLaw n v (secondPrior n β s u))) (hf1 : ∀ V, f V ≤ 1)
    (hfexp : ∀ V, f V ≤ Real.exp (k + β * ∑ p, w p * plaquetteAction p V)) :
    (∫ V, f V ∂coarseLaw n v (secondPrior n β s u)) ≤
      Real.exp (α * k + thirdEntropy * ∑ p, α * w p / thirdWilsonRate) := by
  let μ := coarseLaw n v (secondPrior n β s u)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_normalizedLaw volume _
    (coarseDensity_pos _ _ _ (secondPrior_pos n β s u))
  exact integral_le_of_local_debit n μ f w thirdWilsonRate_pos hα hw hcap hf hf1 hfexp
    (third_fractional_source n hβ hs hu hv)

end Mettapedia.QuantumTheory.YangMills.WilsonRetainedOccupation
