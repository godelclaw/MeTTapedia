/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonKernelGaugeOrbit
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLines
import Mathlib.Probability.Moments.Covariance

/-!
# Gauge response of the full pinned Wilson marginal

A cell-constant gauge transformation of the selected current coordinates
can be moved to the outgoing retained field. The complementary current
coordinates and the entire older prior keep their Haar integrations.
If the moved outgoing means have their supports among the pins, the
remaining ratio is an explicit function of the pinned fields.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Finset MeasureTheory
open scoped Classical Topology Quaternion InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonPinnedGaugeResponse

open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open WilsonMaxwellBlock (lowerSite lowerSite_add_step lowerSite_doubleSite parity)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates
open SU2WilsonBlockIntegration (potential)
open SU2WilsonAveragedKernel (rho weight pairing pairing_eq_re)
open SU2WilsonAveragedBlock (Field coarseDensity density density_pos)
open SU2WilsonAveragedPaths (mean)
open SU2WilsonAveragedRooted (RootIndex RootConfig rootedSection rootedSection_one mean_referenceLift)
open SU2WilsonAveragedRegional (rootLink meanSupport mean_rootedSection_depends)
open WilsonKernelGaugeOrbit (fillRoots selectedWeight selectedWeight_pos wilsonPrefix_gauge)
open WilsonRegionalMinimum (currentWeight wilsonPrefix wilsonPrefix_pos)

variable {n : ℕ}

/-- Extend a site gauge constantly on the cells of the rooted current chart. -/
def cellGauge (g : Site 4 n → SU2) : Site 4 (doubleIndex n) → SU2 :=
  fun x => g (lowerSite x)

@[simp] theorem cellGauge_doubleSite (g : Site 4 n → SU2) (x : Site 4 n) :
    cellGauge g (doubleSite x) = g x := by
  simp [cellGauge]

private lemma undoGauge (g : Site 4 n → SU2) (V : Field n) :
    gaugeAct g (gaugeAct g⁻¹ V) = V := by
  funext l
  simp only [gaugeAct, Pi.inv_apply, inv_inv]
  group

private lemma rootedSection_rootLink (V : Field n) (u : RootConfig n) (i : RootIndex n) :
    rootedSection n V u (rootLink n i) = u i * referenceLift V (rootLink n i) := by
  have h := WilsonRootNoiseBirth.noise_rootLink n V u i
  have hg : gaugeFix (rootedSection n V u) = rootedSection n V u :=
    SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField n _ _
  rw [WilsonRootNoiseBirth.noise, hg] at h
  exact (mul_inv_eq_iff_eq_mul).mp h

/-- Act on one relative root while keeping the reference chart fixed. -/
def gaugeRootValue (g : Site 4 n → SU2) (V : Field n) (i : RootIndex n) (u : SU2) : SU2 :=
  let e := rootLink n i
  let R := referenceLift V e
  (cellGauge g e.1 * u) * (R * (cellGauge g (e.1 + step e.2))⁻¹ * R⁻¹)

def gaugeRoots (g : Site 4 n → SU2) (V : Field n) (u : RootConfig n) : RootConfig n :=
  fun i => gaugeRootValue g V i (u i)

theorem rootedSection_gaugeRoots (g : Site 4 n → SU2) (V : Field n) (u : RootConfig n) :
    rootedSection n V (gaugeRoots g V u) = gaugeAct (cellGauge g) (rootedSection n V u) := by
  funext e
  by_cases he : IsTree e
  · have ht (v : RootConfig n) : rootedSection n V v e = 1 :=
      SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField_tree n _ _ e he
    rw [gaugeAct, ht, ht]
    simp [cellGauge, lowerSite_add_step, he.1]
  · obtain ⟨i, hi⟩ := SU2WilsonAveragedFourier.freeEdge_surjective n e he
    rw [← WilsonConditionalCenter.rootLink_eq_freeEdge] at hi
    rw [← hi, gaugeAct, rootedSection_rootLink, rootedSection_rootLink]
    simp only [gaugeRoots, gaugeRootValue]
    group

private lemma density_gauge_input (g : Site 4 n → SU2) (s : ℝ) (V : Field n)
    (U : Field (doubleIndex n)) :
    density n s (V, gaugeAct (cellGauge g) U) = density n s (gaugeAct g⁻¹ V, U) := by
  have h := SU2WilsonAveragedHaarFrames.density_gauge_compatible s g (cellGauge g)
    (cellGauge_doubleSite g) (gaugeAct g⁻¹ V) U
  rwa [undoGauge] at h

private lemma integral_pins_gauge (V : Field n) (S : Finset (RootIndex n))
    (g : Site 4 n → SU2) (u : RootConfig n) (F : C(Field (doubleIndex n), ℝ)) :
    (∫ b : {i : RootIndex n // i ∉ S} → SU2,
      F (rootedSection n V (fillRoots S (gaugeRoots g V u) b))) =
      ∫ b : {i : RootIndex n // i ∉ S} → SU2,
        F (gaugeAct (cellGauge g) (rootedSection n V (fillRoots S u b))) := by
  let B := {i : RootIndex n // i ∉ S} → SU2
  let rotate (b : B) : B := fun i => gaugeRootValue g V i.val (b i)
  have hm : MeasurePreserving rotate (volume : Measure B) volume := by
    apply measurePreserving_pi (fun _ => (volume : Measure SU2)) (fun _ => volume)
    intro i
    exact (measurePreserving_mul_right volume _).comp (measurePreserving_mul_left volume _)
  have hfill (b : B) : fillRoots S (gaugeRoots g V u) (rotate b) =
      gaugeRoots g V (fillRoots S u b) := by
    funext i
    by_cases hi : i ∈ S <;> simp [fillRoots, gaugeRoots, rotate, hi]
  let f (b : B) := F (rootedSection n V (fillRoots S (gaugeRoots g V u) b))
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have hIntegral := integral_map_of_stronglyMeasurable
    (μ := (volume : Measure B)) hm.measurable hf.stronglyMeasurable
  rw [hm.map_eq] at hIntegral
  change (∫ b : B, f b) = _
  rw [hIntegral]
  apply integral_congr_ae
  filter_upwards [] with b
  simp only [f, hfill, rootedSection_gaugeRoots]

/-- With arbitrary pins and site gauges, the exact response equals a retained
field change in the outgoing kernel. The rooted chart stays at the base
field and the actual prior and mark are integrated over the full complement. -/
theorem selectedWeight_gaugeRoots (s : ℝ)
    (A : C(Field (doubleIndex (doubleIndex n)), ℝ))
    (hA : ∀ g X, A (gaugeAct g X) = A X) (V : Field n) (S : Finset (RootIndex n))
    (M : C(Field (doubleIndex n), ℝ)) (hM : ∀ g U, M (gaugeAct g U) = M U)
    (g : Site 4 n → SU2) (u : RootConfig n) :
    selectedWeight n s A V S M (gaugeRoots g V u) =
      ∫ b : {i : RootIndex n // i ∉ S} → SU2,
        let U := rootedSection n V (fillRoots S u b)
        coarseDensity (doubleIndex n) s A U * density n s (gaugeAct g⁻¹ V, U) * M U := by
  let F : C(Field (doubleIndex n), ℝ) :=
    ⟨fun U => coarseDensity (doubleIndex n) s A U * density n s (V, U) * M U, by fun_prop⟩
  have h := integral_pins_gauge V S g u F
  change (∫ b, F (rootedSection n V (fillRoots S (gaugeRoots g V u) b))) = _
  rw [h]
  apply integral_congr_ae
  filter_upwards [] with b
  simp only [F, ContinuousMap.coe_mk, SU2WilsonAveragedGauge.coarseDensity_gauge _ _ A hA,
    hM, density_gauge_input]

private lemma density_output_change (s : ℝ) (V W : Field n) (U : Field (doubleIndex n)) :
    density n s (W, U) =
      Real.exp (s * ∑ l, (pairing (W l) (mean U l) - pairing (V l) (mean U l))) *
        density n s (V, U) := by
  have hr (q : ℍ) (v w : SU2) : rho s q w =
      Real.exp (s * (pairing w q - pairing v q)) * rho s q v := by
    simp only [rho, weight, ContinuousMap.coe_mk, ← mul_div_assoc, ← Real.exp_add]
    congr 2
    ring
  change (∏ l, rho s (mean U l) (W l)) = _ * (∏ l, rho s (mean U l) (V l))
  rw [mul_sum, Real.exp_sum, ← prod_mul_distrib]
  exact prod_congr rfl (fun l _ => hr _ _ _)

/-- The outgoing gauge cost uses the actual mean at the fixed pins. -/
def outgoingGaugeCost (s : ℝ) (V : Field n) (g : Site 4 n → SU2) (u : RootConfig n) : ℝ :=
  s * ∑ l, (pairing (V l) (mean (rootedSection n V u) l) -
    pairing (gaugeAct g⁻¹ V l) (mean (rootedSection n V u) l))

private lemma density_pins_output_change (s : ℝ) (V : Field n) (S : Finset (RootIndex n))
    (g : Site 4 n → SU2)
    (hS : ∀ l, gaugeAct g⁻¹ V l ≠ V l → meanSupport n l ⊆ S)
    (u : RootConfig n) (b : {i : RootIndex n // i ∉ S} → SU2) :
    let U := rootedSection n V (fillRoots S u b)
    density n s (gaugeAct g⁻¹ V, U) =
      Real.exp (-outgoingGaugeCost s V g u) * density n s (V, U) := by
  let U := rootedSection n V (fillRoots S u b)
  have he : s * ∑ l, (pairing (gaugeAct g⁻¹ V l) (mean U l) - pairing (V l) (mean U l)) =
      -outgoingGaugeCost s V g u := by
    rw [outgoingGaugeCost, ← mul_neg, ← sum_neg_distrib]
    congr 1
    apply sum_congr rfl
    intro l _
    by_cases hl : gaugeAct g⁻¹ V l = V l
    · rw [hl]
      simp
    · have hm : mean U l = mean (rootedSection n V u) l :=
        mean_rootedSection_depends n V l _ u
          (fun i hi => by simp [fillRoots, hS l hl hi])
      rw [hm]
      ring
  change density n s (gaugeAct g⁻¹ V, U) = _
  rw [density_output_change s V (gaugeAct g⁻¹ V) U, he]

/-- When every moved outgoing mean is determined by the pins, all score
variance along the compensated gauge motion cancels from the partition
ratio. The identity retains the earlier Wilson law and every normalizer. -/
theorem selectedWeight_gaugeRoots_supported (s : ℝ)
    (A : C(Field (doubleIndex (doubleIndex n)), ℝ))
    (hA : ∀ g X, A (gaugeAct g X) = A X) (V : Field n) (S : Finset (RootIndex n))
    (M : C(Field (doubleIndex n), ℝ)) (hM : ∀ g U, M (gaugeAct g U) = M U)
    (g : Site 4 n → SU2)
    (hS : ∀ l, gaugeAct g⁻¹ V l ≠ V l → meanSupport n l ⊆ S) (u : RootConfig n) :
    selectedWeight n s A V S M (gaugeRoots g V u) =
      Real.exp (-outgoingGaugeCost s V g u) * selectedWeight n s A V S M u := by
  rw [selectedWeight_gaugeRoots s A hA V S M hM g u, selectedWeight, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with b
  simp only [currentWeight, ContinuousMap.coe_mk, density_pins_output_change s V S g hS u b]
  ring

/-- The likelihood of the current pins and the retained field at a fixed
older field. This integrates all unpinned current coordinates against Haar. -/
def pinnedLikelihood (s : ℝ) (V : Field n) (S : Finset (RootIndex n))
    (u : RootConfig n) (X : Field (doubleIndex (doubleIndex n))) : ℝ :=
  ∫ b : {i : RootIndex n // i ∉ S} → SU2,
    let U := rootedSection n V (fillRoots S u b)
    density (doubleIndex n) s (U, X) * density n s (V, U)

theorem pinnedLikelihood_pos (s : ℝ) (V : Field n) (S : Finset (RootIndex n))
    (u : RootConfig n) (X : Field (doubleIndex (doubleIndex n))) :
    0 < pinnedLikelihood s V S u X :=
  WilsonBlockElimination.partition_pos volume
    ⟨fun b => let U := rootedSection n V (fillRoots S u b)
      density (doubleIndex n) s (U, X) * density n s (V, U), by fun_prop⟩
    (fun _ => mul_pos (density_pos _ _ _) (density_pos _ _ _))

@[fun_prop] theorem continuous_pinnedLikelihood (s : ℝ) (V : Field n)
    (S : Finset (RootIndex n)) (u : RootConfig n) :
    Continuous (pinnedLikelihood s V S u) := by
  let B := {i : RootIndex n // i ∉ S} → SU2
  let U (b : B) := rootedSection n V (fillRoots S u b)
  let F (X : Field (doubleIndex (doubleIndex n))) (b : B) :=
    density (doubleIndex n) s (U b, X) * density n s (V, U b)
  have hF : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F U
    fun_prop
  have h := continuous_parametric_integral_of_continuous
    (μ := (volume : Measure B)) (f := F) hF (s := Set.univ) isCompact_univ
  simp only [Measure.restrict_univ] at h
  change Continuous (fun X => ∫ b : B, F X b)
  exact h

/-- The older posterior uses the exact generated prior times the current
likelihood. This is the same normalizer as the existing pinned density. -/
theorem selectedWeight_eq_integral_pinnedLikelihood (s : ℝ)
    (A : C(Field (doubleIndex (doubleIndex n)), ℝ)) (V : Field n)
    (S : Finset (RootIndex n)) (u : RootConfig n) :
    selectedWeight n s A V S 1 u =
      ∫ X, A X * pinnedLikelihood s V S u X := by
  let B := {i : RootIndex n // i ∉ S} → SU2
  let U (b : B) := rootedSection n V (fillRoots S u b)
  let F (p : B × Field (doubleIndex (doubleIndex n))) :=
    A p.2 * density (doubleIndex n) s (U p.1, p.2) * density n s (V, U p.1)
  have hc : Continuous F := by dsimp only [F, U]; fun_prop
  have hi := CompactTransferGap.IntegralKernel.integrable_continuous_fun
    ((volume : Measure B).prod volume) hc
  calc
    selectedWeight n s A V S 1 u = ∫ b : B, ∫ X, F (b, X) := by
      apply integral_congr_ae
      filter_upwards [] with b
      change coarseDensity (doubleIndex n) s A (U b) * density n s (V, U b) * 1 = _
      rw [mul_one]
      change (∫ X, A X * density (doubleIndex n) s (U b, X)) * density n s (V, U b) = _
      rw [← integral_mul_const]
    _ = ∫ X, ∫ b : B, F (b, X) := integral_integral_swap hi
    _ = ∫ X, A X * pinnedLikelihood s V S u X := by
      apply integral_congr_ae
      filter_upwards [] with X
      rw [pinnedLikelihood, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with b
      change (A X * density (doubleIndex n) s (U b, X)) * density n s (V, U b) = _
      rw [mul_assoc]

/-- The same factorization holds before integrating the older field. It
uses a simultaneous, fixed product-Haar gauge change on that field. -/
theorem pinnedLikelihood_gaugeRoots_supported (s : ℝ) (V : Field n)
    (S : Finset (RootIndex n)) (g : Site 4 n → SU2)
    (hS : ∀ l, gaugeAct g⁻¹ V l ≠ V l → meanSupport n l ⊆ S)
    (u : RootConfig n) (X : Field (doubleIndex (doubleIndex n))) :
    pinnedLikelihood s V S (gaugeRoots g V u) (gaugeAct (cellGauge (cellGauge g)) X) =
      Real.exp (-outgoingGaugeCost s V g u) * pinnedLikelihood s V S u X := by
  let X' := gaugeAct (cellGauge (cellGauge g)) X
  let F : C(Field (doubleIndex n), ℝ) :=
    ⟨fun U => density (doubleIndex n) s (U, X') * density n s (V, U), by fun_prop⟩
  have h := integral_pins_gauge V S g u F
  change (∫ b, F (rootedSection n V (fillRoots S (gaugeRoots g V u) b))) = _
  rw [h, pinnedLikelihood, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with b
  let U := rootedSection n V (fillRoots S u b)
  change density (doubleIndex n) s (gaugeAct (cellGauge g) U, X') *
    density n s (V, gaugeAct (cellGauge g) U) = _
  rw [show density (doubleIndex n) s (gaugeAct (cellGauge g) U, X') =
      density (doubleIndex n) s (U, X) from
    SU2WilsonAveragedHaarFrames.density_gauge_compatible s (cellGauge g)
      (cellGauge (cellGauge g)) (cellGauge_doubleSite (cellGauge g)) U X,
    density_gauge_input, density_pins_output_change s V S g hS u b]
  ring

/-- The compensated score in the older conditional is deterministic. Any
gauge-invariant older prior contributes zero along the same Haar change. -/
theorem pinnedLikelihood_compensated_score (s : ℝ) (V : Field n)
    (S : Finset (RootIndex n)) (u : RootConfig n) (g : ℝ → Site 4 n → SU2)
    (hS : ∀ t l, gaugeAct (g t)⁻¹ V l ≠ V l → meanSupport n l ⊆ S)
    (X : Field (doubleIndex (doubleIndex n))) (t : ℝ) :
    deriv (fun r => -Real.log (pinnedLikelihood s V S (gaugeRoots (g r) V u)
      (gaugeAct (cellGauge (cellGauge (g r))) X))) t =
      deriv (fun r => outgoingGaugeCost s V (g r) u) t := by
  have he (r : ℝ) : -Real.log (pinnedLikelihood s V S (gaugeRoots (g r) V u)
      (gaugeAct (cellGauge (cellGauge (g r))) X)) =
      outgoingGaugeCost s V (g r) u + (-Real.log (pinnedLikelihood s V S u X)) := by
    rw [pinnedLikelihood_gaugeRoots_supported s V S (g r) (hS r) u X,
      Real.log_mul (Real.exp_ne_zero _) (pinnedLikelihood_pos s V S u X).ne', Real.log_exp]
    ring
  rw [funext he, deriv_add_const']

/-- The older field of the actual pinned Wilson law at a specified prefix
depth. Its normalization is the integral in
`selectedWeight_eq_integral_pinnedLikelihood`. -/
def wilsonPinnedOlderWeight (h : ℕ) (β : ℝ) (V : Field n)
    (S : Finset (RootIndex n)) (u : RootConfig n) :
    C(Field (doubleIndex (doubleIndex n)), ℝ) :=
  ⟨fun X => wilsonPrefix n h β X * pinnedLikelihood (4*β) V S u X, by fun_prop⟩

/-- The adjusted older covariance is zero for supported gauge motions,
under the full pinned posterior at any actual Wilson prefix depth. -/
theorem wilson_pinned_gauge_covariance_zero (h : ℕ) (β : ℝ) (V : Field n)
    (S : Finset (RootIndex n)) (u : RootConfig n) (g : ℝ → Site 4 n → SU2)
    (hS : ∀ t l, gaugeAct (g t)⁻¹ V l ≠ V l → meanSupport n l ⊆ S)
    (F : Field (doubleIndex (doubleIndex n)) → ℝ) :
    let W := wilsonPinnedOlderWeight h β V S u
    let R := fun X => deriv (fun r =>
      -Real.log (wilsonPinnedOlderWeight h β V S (gaugeRoots (g r) V u)
        (gaugeAct (cellGauge (cellGauge (g r))) X))) 0
    ProbabilityTheory.covariance F R (WilsonBlockElimination.normalizedLaw volume W) = 0 := by
  let W := wilsonPinnedOlderWeight h β V S u
  let s := 4*β
  have hW (X : Field (doubleIndex (doubleIndex n))) : 0 < W X :=
    mul_pos (wilsonPrefix_pos n h β X) (pinnedLikelihood_pos s V S u X)
  let μ := WilsonBlockElimination.normalizedLaw volume W
  let : IsProbabilityMeasure μ :=
    WilsonBlockElimination.isProbabilityMeasure_normalizedLaw volume W hW
  have hR (X : Field (doubleIndex (doubleIndex n))) :
      deriv (fun r => -Real.log (wilsonPinnedOlderWeight h β V S (gaugeRoots (g r) V u)
        (gaugeAct (cellGauge (cellGauge (g r))) X))) 0 =
        deriv (fun r => outgoingGaugeCost s V (g r) u) 0 := by
    have he (r : ℝ) :
        -Real.log (wilsonPinnedOlderWeight h β V S (gaugeRoots (g r) V u)
          (gaugeAct (cellGauge (cellGauge (g r))) X)) =
        -Real.log (pinnedLikelihood s V S (gaugeRoots (g r) V u)
          (gaugeAct (cellGauge (cellGauge (g r))) X)) - Real.log (wilsonPrefix n h β X) := by
      simp only [wilsonPinnedOlderWeight, ContinuousMap.coe_mk, wilsonPrefix_gauge n h β]
      rw [Real.log_mul (wilsonPrefix_pos n h β X).ne'
        (pinnedLikelihood_pos s V S _ _).ne']
      ring
    rw [funext he, deriv_sub_const]
    exact pinnedLikelihood_compensated_score s V S u g hS X 0
  dsimp only
  simp_rw [hR]
  exact ProbabilityTheory.covariance_const_right _

/-- The exact supported gauge cost at the aligned pins, with the actual
Wilson prefix of any finite depth at width four. -/
theorem wilson_aligned_gauge_pins_log (h : ℕ) (β : ℝ) (V : Field n)
    (S : Finset (RootIndex n)) (M : C(Field (doubleIndex n), ℝ))
    (hM : ∀ g U, M (gaugeAct g U) = M U) (hMpos : ∀ U, 0 < M U)
    (g : Site 4 n → SU2) (hS : ∀ l, gaugeAct g⁻¹ V l ≠ V l → meanSupport n l ⊆ S) :
    let W := selectedWeight n (4*β) (wilsonPrefix n h β) V S M
    (-Real.log (W (gaugeRoots g V 1))) =
      -Real.log (W 1) + 4*β*(∑ l, potential (gaugeAct g⁻¹ V l * (V l)⁻¹)) := by
  dsimp only
  rw [selectedWeight_gaugeRoots_supported (4*β) _ (wilsonPrefix_gauge n h β) V S M hM g hS 1,
    Real.log_mul (Real.exp_ne_zero _) (selectedWeight_pos n (4*β) _
      (wilsonPrefix_pos n h β) V S M hMpos 1).ne', Real.log_exp]
  have hc : outgoingGaugeCost (4*β) V g 1 =
      4*β*(∑ l, potential (gaugeAct g⁻¹ V l * (V l)⁻¹)) := by
    rw [outgoingGaugeCost, rootedSection_one]
    congr 1
    apply sum_congr rfl
    intro l _
    rw [mean_referenceLift]
    have hself : pairing (V l) (quaternion (V l)) = 1 := by
      rw [pairing, real_inner_self_eq_norm_sq, norm_quaternion, one_pow]
    rw [hself, pairing_eq_re, ← SU2WilsonAveragedLinearization.quaternion_inv_star,
      ← quaternion_mul, SU2WilsonBlockIntegration.Thermal.potential_eq, scalar_eq_quaternion_re]
  linarith only [hc]

private lemma potential_relative (w v : SU2) : potential (w*v⁻¹) = 1-pairing w (quaternion v) := by
  rw [SU2WilsonBlockIntegration.Thermal.potential_eq, scalar_eq_quaternion_re,
    pairing_eq_re, ← SU2WilsonAveragedLinearization.quaternion_inv_star, ← quaternion_mul]

private lemma gauge_potential_inv (V : Field n) (g : Site 4 n → SU2) (l : Link 4 n) :
    potential (gaugeAct g⁻¹ V l * (V l)⁻¹) = potential (gaugeAct g V l * (V l)⁻¹) := by
  have h := SU2WilsonAveragedKernel.pairing_frame (g l.1) (g (l.1+step l.2))
    (gaugeAct g⁻¹ V l) (quaternion (V l))
  change pairing (gaugeAct g (gaugeAct g⁻¹ V) l)
    (SU2WilsonAveragedKernel.frame (g l.1) (g (l.1+step l.2)) (quaternion (V l))) = _ at h
  rw [undoGauge, SU2WilsonAveragedKernel.frame_quaternion] at h
  change pairing (V l) (quaternion (gaugeAct g V l)) = _ at h
  rw [potential_relative, potential_relative, ← h, pairing, pairing, real_inner_comm]

/-- Along any smooth compatible site-gauge curve at the aligned pins,
the actual selected group cost has exactly half the starting coupling
times the squared native motion of the whole current reference field. -/
theorem wilson_aligned_gauge_pins_second (h : ℕ) (β : ℝ) (V : Field n)
    (S : Finset (RootIndex n)) (M : C(Field (doubleIndex n), ℝ))
    (hM : ∀ g U, M (gaugeAct g U) = M U) (hMpos : ∀ U, 0 < M U)
    (g : ℝ → Site 4 n → SU2) (hg₀ : g 0 = 1)
    (hg : ∀ l, ContDiff ℝ 2 (fun t => quaternion (gaugeAct (g t) V l)))
    (hS : ∀ t l, gaugeAct (g t)⁻¹ V l ≠ V l → meanSupport n l ⊆ S) :
    let W := selectedWeight n (4*β) (wilsonPrefix n h β) V S M
    let u := fun t => gaugeRoots (g t) V 1
    deriv (deriv (fun t => -Real.log (W (u t)))) 0 =
      (β/2)*∑ e, ‖deriv (fun t => quaternion (rootedSection n V (u t) e)) 0‖^2 := by
  let W := selectedWeight n (4*β) (wilsonPrefix n h β) V S M
  let u := fun t => gaugeRoots (g t) V (1 : RootConfig n)
  let q (l : Link 4 n) (t : ℝ) := gaugeAct (g t) V l
  let f (l : Link 4 n) (t : ℝ) := potential (q l t * (V l)⁻¹)
  let b (l : Link 4 n) := ‖deriv (fun t => quaternion (q l t)) 0‖
  have he : (fun t => -Real.log (W (u t))) =
      fun t => 4*β*(∑ l, f l t) + (-Real.log (W 1)) := by
    funext t
    have hlog := wilson_aligned_gauge_pins_log h β V S M hM hMpos (g t) (hS t)
    simp_rw [gauge_potential_inv] at hlog
    exact hlog.trans (add_comm _ _)
  have hf (l : Link 4 n) : ContDiff ℝ 2 (fun t => quaternion (q l t * (V l)⁻¹)) := by
    simpa only [quaternion_mul] using (hg l).mul contDiff_const
  have hq₀ (l : Link 4 n) : q l 0 * (V l)⁻¹ = 1 := by
    simp [q, hg₀, gaugeAct]
  have hpot (l : Link 4 n) : deriv (deriv (f l)) 0 = (b l)^2 := by
    have hh := (SU2WilsonAveragedHessian.potential_hessian _ (hf l) (hq₀ l)).deriv
    change deriv (deriv (f l)) 0 =
      ‖deriv (fun t => quaternion (q l t * (V l)⁻¹)) 0‖^2 at hh
    rw [hh]
    simp only [quaternion_mul]
    rw [((hg l).differentiable (by norm_num)).differentiableAt.hasDerivAt.mul_const _ |>.deriv,
      norm_mul, norm_quaternion, mul_one]
  have hU (t : ℝ) : rootedSection n V (u t) = referenceLift (gaugeAct (g t) V) := by
    change rootedSection n V (gaugeRoots (g t) V 1) = _
    rw [rootedSection_gaugeRoots, rootedSection_one, referenceLift_gaugeAct]
    rfl
  have hmass (e : Link 4 (doubleIndex n)) :
      ‖deriv (fun t => quaternion (rootedSection n V (u t) e)) 0‖ =
        SU2WilsonAveragedLines.crossingLift b e := by
    simp_rw [hU]
    by_cases hp : parity e.1 e.2 = 1
    · simp only [referenceLift, SU2WilsonAveragedLines.crossingLift, hp, ite_true, b, q, halfLink]
      rfl
    · simp only [referenceLift, SU2WilsonAveragedLines.crossingLift, hp, ite_false,
        deriv_const, norm_zero]
  change deriv (deriv (fun t => -Real.log (W (u t)))) 0 =
    (β/2)*∑ e, ‖deriv (fun t => quaternion (rootedSection n V (u t) e)) 0‖^2
  rw [he, deriv_add_const', SU2WilsonAveragedSmallFieldHessian.deriv2_const_mul,
    SU2WilsonAveragedSmallFieldHessian.deriv2_sum f (fun l =>
      (SU2WilsonAveragedHessian.contDiff_potential _ (hf l)).contDiffAt)]
  simp_rw [hpot, hmass]
  rw [SU2WilsonAveragedLines.crossingLift_mass]
  ring

/-- The supported gauge sector has a depth-uniform reserve on the
selected native directions. This is curvature along the gauge curve
of the group-valued pins, with the complete earlier Wilson history. -/
theorem wilson_aligned_gauge_pins_reserve (h : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (V : Field n) (S : Finset (RootIndex n)) (M : C(Field (doubleIndex n), ℝ))
    (hM : ∀ g U, M (gaugeAct g U) = M U) (hMpos : ∀ U, 0 < M U)
    (g : ℝ → Site 4 n → SU2) (hg₀ : g 0 = 1)
    (hg : ∀ l, ContDiff ℝ 2 (fun t => quaternion (gaugeAct (g t) V l)))
    (hS : ∀ t l, gaugeAct (g t)⁻¹ V l ≠ V l → meanSupport n l ⊆ S) :
    let W := selectedWeight n (4*β) (wilsonPrefix n h β) V S M
    let u := fun t => gaugeRoots (g t) V 1
    (β/2)*(∑ i ∈ S, ‖deriv (fun t => quaternion (rootedSection n V (u t) (rootLink n i))) 0‖^2) ≤
      deriv (deriv (fun t => -Real.log (W (u t)))) 0 := by
  dsimp only
  rw [wilson_aligned_gauge_pins_second h β V S M hM hMpos g hg₀ hg hS]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let f (e : Link 4 (doubleIndex n)) :=
    ‖deriv (fun t => quaternion (rootedSection n V (gaugeRoots (g t) V 1) e)) 0‖^2
  change (∑ i ∈ S, f (rootLink n i)) ≤ ∑ e, f e
  rw [← sum_image (fun i _ j _ h => SU2WilsonAveragedRegional.rootLink_injective n h)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _ => sq_nonneg _)

/-- The incoming contribution to the score at aligned output pins, for
one native pin rotation. The other adjacent kernel adds a term independent
of the older field when all current links are fixed. -/
def incomingPinScore (s : ℝ) (l : Link 4 n) (a : Vector)
    (X : Field (doubleIndex n)) : ℝ :=
  deriv (fun r : ℝ => -Real.log (density n s
    (Function.update (1 : Field n) l (expChart (r • a)), X))) 0

theorem incomingPinScore_eq (s : ℝ) (l : Link 4 n) (a : Vector)
    (X : Field (doubleIndex n)) :
    incomingPinScore s l a X = -s * ⟪imaginary a, mean X l⟫_ℝ := by
  let P (r : ℝ) := Function.update (1 : Field n) l (expChart (r • a))
  have h (r : ℝ) :
      -Real.log (density n s (P r, X)) =
        (-s) * pairing (expChart (r • a)) (mean X l) +
          (s * pairing 1 (mean X l) - Real.log (density n s (1, X))) := by
    rw [density_output_change s 1 (P r) X, Real.log_mul (Real.exp_ne_zero _)
      (density_pos n s (1, X)).ne', Real.log_exp]
    have hrow :
        (∑ e, (pairing (P r e) (mean X e) - pairing (1 : SU2) (mean X e))) =
        pairing (expChart (r • a)) (mean X l) - pairing (1 : SU2) (mean X l) := by
      rw [sum_eq_single l]
      · simp only [P, Function.update_self]
      · intro e _ he
        simp [P, Function.update_of_ne he]
      · simp
    simp only [Pi.one_apply, hrow]
    ring
  change deriv (fun r => -Real.log (density n s (P r, X))) 0 = _
  rw [funext h, deriv_add_const']
  have hd := HasDerivAt.inner ℝ (SU2WilsonAveragedHessian.hasDerivAt_expChart a)
    (hasDerivAt_const (0 : ℝ) (mean X l))
  simpa only [pairing, inner_zero_right, zero_add] using (hd.const_mul (-s)).deriv

/-- An exact rooted pure-gauge family on the older lattice. -/
def olderGaugeRay (a : Site 4 n → Vector) (t : ℝ) : Field (doubleIndex n) :=
  referenceLift (gaugeAct (fun x => expChart (t • a x)) (1 : Field n))

theorem olderGaugeRay_holonomy (a : Site 4 n → Vector) (t : ℝ)
    (p : Plaquette 4 (doubleIndex n)) :
    holonomy (fun i => olderGaugeRay a t (linkAt p i)) = 1 := by
  rw [olderGaugeRay, referenceLift_gaugeAct, referenceLift_one, holonomy_gaugeAct]
  simp [holonomy]

theorem olderGaugeRay_closed_walk (a : Site 4 n → Vector) (t : ℝ)
    (x : Site 4 (doubleIndex n)) (ds : List (Fin 4))
    (hx : SU2WilsonAveragedPaths.endpoint x ds = x) :
    SU2WilsonAveragedPaths.walk (olderGaugeRay a t) x ds = 1 := by
  rw [olderGaugeRay, referenceLift_gaugeAct, referenceLift_one, SU2WilsonAveragedPaths.walk_gauge,
    SU2WilsonAveragedLinearization.walk_one, hx, mul_one, mul_inv_cancel]

/-- The incoming pin score detects a pure gauge of the older field even
though every plaquette and winding holonomy of that field stays trivial. -/
theorem incomingPinScore_pureGauge_deriv (s : ℝ) (l : Link 4 n)
    (a : Site 4 n → Vector) (b : Vector) :
    deriv (fun t => incomingPinScore s l b (olderGaugeRay a t)) 0 =
      -s * ⟪imaginary b, imaginary (a l.1 - a (l.1+step l.2))⟫_ℝ := by
  simp_rw [incomingPinScore_eq]
  have hmean (t : ℝ) :
      mean (olderGaugeRay a t) l = quaternion (expChart (t • a l.1)) *
        star (quaternion (expChart (t • a (l.1+step l.2)))) := by
    simp only [olderGaugeRay, mean_referenceLift, gaugeAct, Pi.one_apply, mul_one,
      quaternion_mul, SU2WilsonAveragedLinearization.quaternion_inv_star]
  simp_rw [hmean]
  have ha := SU2WilsonAveragedHessian.hasDerivAt_expChart (a l.1)
  have hb := (starL' ℝ : ℍ ≃L[ℝ] ℍ).hasFDerivAt.comp_hasDerivAt 0
    (SU2WilsonAveragedHessian.hasDerivAt_expChart (a (l.1+step l.2)))
  have hq := ha.mul hb
  simp only [Function.comp_def, ContinuousLinearEquiv.coe_coe, starL'_apply, zero_smul,
    expChart_zero, quaternion_one, star_one, mul_one, one_mul, SU2WilsonAveragedHessian.imaginary_star,
    ← sub_eq_add_neg, ← map_sub] at hq
  have hi := HasDerivAt.inner ℝ (hasDerivAt_const (0 : ℝ) (imaginary b)) hq
  simpa only [Pi.mul_apply, inner_zero_left, add_zero] using (hi.const_mul (-s)).deriv

theorem incomingPinScore_pureGauge_nonzero {s : ℝ} (hs : 0 < s)
    (l : Link 4 n) {a : Vector} (ha : a ≠ 0) :
    let ξ (x : Site 4 n) := if x = l.1 then a else 0
    deriv (fun t => incomingPinScore s l a (olderGaugeRay ξ t)) 0 = -s * ‖a‖^2 ∧
      deriv (fun t => incomingPinScore s l a (olderGaugeRay ξ t)) 0 < 0 := by
  dsimp only
  have hhead : l.1 + step l.2 ≠ l.1 := by
    intro h
    have hh := WilsonKernelGaugeOrbit.noBoth_singleton l.1 l (Set.mem_singleton _)
    exact hh (Set.mem_singleton_iff.mpr h)
  have h := incomingPinScore_pureGauge_deriv s l
    (fun x => if x = l.1 then a else 0) a
  simp only [ite_true, hhead, ite_false, sub_zero, real_inner_self_eq_norm_sq, norm_imaginary] at h
  exact ⟨h, h.trans_lt (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hs)
    (sq_pos_of_pos (norm_pos_iff.mpr ha)))⟩

private lemma expChart_add_axis (a : Vector) (x y : ℝ) :
    expChart (x • a) * expChart (y • a) = expChart ((x+y) • a) := by
  let : NormedAlgebra ℚ ℍ := NormedAlgebra.restrictScalars ℚ ℝ ℍ
  apply quaternion_injective
  simp only [quaternion_mul, quaternion_expChart, add_smul, map_add, map_smul]
  have hc : Commute (x • imaginary a) (y • imaginary a) := by
    unfold Commute SemiconjBy
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm x y]
  exact (NormedSpace.exp_add_of_commute hc).symm

private lemma expChart_sub_axis (a : Vector) (x y : ℝ) :
    expChart (x • a) * (expChart (y • a))⁻¹ = expChart ((x-y) • a) := by
  apply mul_inv_eq_iff_eq_mul.mpr
  rw [expChart_add_axis, sub_add_cancel]

/-- A site profile in a single Lie algebra direction, with its actual
rooted link tangent in the cell chart. -/
def axisRootTangent (v : Site 4 n → ℝ) (a : Vector) (i : RootIndex n) : Vector :=
  let e := rootLink n i
  (v (lowerSite e.1) - v (lowerSite (e.1+step e.2))) • a

theorem gaugeRoots_axis_expChart (V : Field n) (v : Site 4 n → ℝ) (a : Vector)
    (hV : ∀ (l : Link 4 n) (r : ℝ), Commute (V l) (expChart (r • a)))
    (t : ℝ) (i : RootIndex n) :
    gaugeRoots (fun x => expChart ((t*v x) • a)) V 1 i =
      expChart (t • axisRootTangent v a i) := by
  let e := rootLink n i
  let x := t*v (lowerSite e.1)
  let y := t*v (lowerSite (e.1+step e.2))
  let R := referenceLift V e
  have hR : Commute R (expChart (y • a)) := by
    unfold R referenceLift
    split_ifs with he
    · exact hV _ _
    · exact Commute.one_left _
  have he : R * (expChart (y • a))⁻¹ * R⁻¹ = (expChart (y • a))⁻¹ := by
    rw [hR.inv_right.eq, mul_assoc, mul_inv_cancel, mul_one]
  change (expChart (x • a) * 1) * (R * (expChart (y • a))⁻¹ * R⁻¹) =
    expChart (t • ((v (lowerSite e.1) - v (lowerSite (e.1+step e.2))) • a))
  rw [mul_one, he, expChart_sub_axis, smul_smul, mul_sub]

/-- On the entire common-axis gauge sector, the exact selected logarithmic
ray has a depth-uniform reserve with the selected Haar contact included.
The pins cover the means of the links across which the site profile varies. -/
theorem wilson_aligned_axis_pins_coordinate_reserve (h : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (V : Field n) (S : Finset (RootIndex n)) (M : C(Field (doubleIndex n), ℝ))
    (hM : ∀ g U, M (gaugeAct g U) = M U) (hMpos : ∀ U, 0 < M U)
    (a : Vector) (v : Site 4 n → ℝ)
    (hV : ∀ (l : Link 4 n) (r : ℝ), Commute (V l) (expChart (r • a)))
    (hS : ∀ (l : Link 4 n), v l.1 ≠ v (l.1+step l.2) → meanSupport n l ⊆ S) :
    let W := selectedWeight n (4*β) (wilsonPrefix n h β) V S M
    let b := axisRootTangent v a
    (β/2+2/3)*(∑ i ∈ S, ‖b i‖^2) ≤
      deriv (deriv (fun t : ℝ => -Real.log (W (fun i => expChart (t • b i))) +
        ∑ i : S, SU2WilsonCoordinates.haarPotential (t • b i))) 0 := by
  let W := selectedWeight n (4*β) (wilsonPrefix n h β) V S M
  let g (t : ℝ) (x : Site 4 n) := expChart ((t*v x) • a)
  let b := axisRootTangent v a
  let L (t : ℝ) := -Real.log (W (fun i => expChart (t • b i)))
  let J (t : ℝ) := ∑ i : S, SU2WilsonCoordinates.haarPotential (t • b i)
  have hg₀ : g 0 = 1 := by funext x; simp [g]
  have hq (x : Site 4 n) : ContDiff ℝ 2 (fun t => quaternion (g t x)) := by
    simpa only [g, mul_smul] using SU2WilsonAveragedHessian.contDiff_expChart (v x • a)
  have hg (l : Link 4 n) : ContDiff ℝ 2 (fun t => quaternion (gaugeAct (g t) V l)) := by
    have hstar : ContDiff ℝ 2 (fun t => star (quaternion (g t (l.1+step l.2)))) :=
      (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp (hq _)
    simp only [gaugeAct, quaternion_mul, SU2WilsonAveragedLinearization.quaternion_inv_star]
    exact ((hq _).mul contDiff_const).mul hstar
  have hSup (t : ℝ) (l : Link 4 n) :
      gaugeAct (g t)⁻¹ V l ≠ V l → meanSupport n l ⊆ S := by
    intro hl
    apply hS l
    intro he
    apply hl
    simp only [gaugeAct, Pi.inv_apply, inv_inv]
    rw [show g t (l.1+step l.2) = g t l.1 by simp only [g, he]]
    have hc : Commute (V l) (g t l.1) := hV l _
    rw [mul_assoc, hc.eq, ← mul_assoc, inv_mul_cancel, one_mul]
  have hcurve (t : ℝ) : gaugeRoots (g t) V 1 = fun i => expChart (t • b i) :=
    funext (gaugeRoots_axis_expChart V v a hV t)
  have hL : ContDiffAt ℝ 2 L 0 := by
    have he (t : ℝ) : L t = -Real.log (W 1) +
        4*β*(∑ l, potential (gaugeAct (g t) V l * (V l)⁻¹)) := by
      have hh := wilson_aligned_gauge_pins_log h β V S M hM hMpos (g t) (hSup t)
      simpa only [hcurve, gauge_potential_inv] using hh
    rw [funext he]
    exact contDiffAt_const.add (contDiffAt_const.mul (ContDiffAt.sum fun l _ =>
      (SU2WilsonAveragedHessian.contDiff_potential _ (by
        simpa only [quaternion_mul] using (hg l).mul
          (contDiff_const (c := quaternion (V l)⁻¹)))).contDiffAt))
  have hJ : ContDiffAt ℝ 2 J 0 :=
    ContDiffAt.sum (fun i _ => WilsonCurrentWard.contDiffAt_haarPotential_line (b i))
  have hreserve := wilson_aligned_gauge_pins_reserve h hβ V S M hM hMpos g hg₀ hg hSup
  simp only [hcurve] at hreserve
  have hspeed (i : RootIndex n) :
      ‖deriv (fun t : ℝ =>
        quaternion (rootedSection n V (fun j => expChart (t • b j)) (rootLink n i))) 0‖ = ‖b i‖ := by
    simp_rw [rootedSection_rootLink, quaternion_mul]
    rw [((SU2WilsonAveragedHessian.hasDerivAt_expChart (b i)).mul_const _).deriv,
      norm_mul, norm_quaternion, mul_one, norm_imaginary]
  simp_rw [hspeed] at hreserve
  change (β/2+2/3)*(∑ i ∈ S, ‖b i‖^2) ≤ deriv (deriv (fun t => L t + J t)) 0
  rw [SU2WilsonAveragedNormalizerHessian.deriv_deriv_add_of_contDiffAt hL hJ,
    WilsonCurrentWard.selectedHaar_ray_second (fun i : S => b i)]
  have hsum : (∑ i : S, ‖b i‖^2) = ∑ i ∈ S, ‖b i‖^2 := by
    rw [Finset.univ_eq_attach]
    exact sum_attach S (fun i => ‖b i‖^2)
  rw [hsum, add_mul]
  exact add_le_add hreserve le_rfl

end Mettapedia.QuantumTheory.YangMills.WilsonPinnedGaugeResponse
