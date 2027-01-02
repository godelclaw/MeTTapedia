/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonHistoryCollarConcentration
import Mettapedia.QuantumTheory.YangMills.WilsonRootNoiseBirth
import Mettapedia.Analysis.PolynomialCutoff
import Mettapedia.ProbabilityTheory.CutoffAvoidance
import Mettapedia.ProbabilityTheory.FiniteExponentialSources

/-!
# Outgoing Wilson sources with held data

The outgoing alignment cost dominates both the peak-relative kernel
cost and the square of the mean-to-target chord, including zero path
means. Its pinned moments use the literal normalized kernels in both
partitions and the spatial boundary load of the full Haar law.
The auxiliary alignment labels refine the density without changing it.
Their score budget uses the squared velocities of the original path words.
-/

noncomputable section
set_option autoImplicit false
open Finset MeasureTheory
open scoped Classical Quaternion InnerProductSpace ContDiff

namespace Mettapedia.QuantumTheory.YangMills.WilsonOutgoingBoundarySource

open StrongCouplingCrossing (Link exponentialVolumeBound holonomy linkAt step)
open SU2WilsonAveragedBlock (Field)
open SU2WilsonAveragedPaths (mean norm_mean_le continuous_mean path)
open SU2WilsonAveragedKernel (pairing abs_pairing_le pairing_frame frame_apply)
open SU2WilsonAveragedClassical (relativeKernelCost pairing_quaternion relativeLink)
open SU2WilsonCoordinates (quaternion norm_quaternion Vector)
open SU2WilsonAveragedRegional (meanSupport mean_rootedSection_depends card_meanSupport_le)
open SU2WilsonAveragedRooted (rootedSection RootConfig rootedDistance_rootedSection)
open SU2WilsonAveragedRootedHistory (NoiseIndex NoiseConfig)
open SU2WilsonAveragedFixedRoot (fixedRootMap fixedWeight continuous_fixedRootMap)
open SU2WilsonAveragedFiniteEnergy (fixedWeight_pos fixedLaw)
open SU2WilsonAveragedPressure (noiseMultiplicity)
open SU2WilsonAveragedRelativeEntropy (coarsestField continuous_coarsestField)
open SU2WilsonAveragedResolvent (origin)
open SU2WilsonAveragedEntropyLocality (sum_exp_origins)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonBlockIntegration (potential potential_bounds)
open SU2WilsonAssembly.Periodic (potential_one)
open WilsonBoundaryScoreForcing (coarsestIndex meanSupport_sum_le)
open WilsonHistoryCollarConcentration
open WilsonHistoryLocalConfinement (upperCostFactor upperCostFactor_pos)
open WilsonPinnedIntegral (weightedProject)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open MaxwellAveragedBlock (Cell)
open WilsonDyadicGeometry (doubleIndex blockField doubleSite)
open WilsonBlockGauge (gaugeFix referenceLift linkNeighborhood card_linkNeighborhood_le
  length length_sq_potential seminorm_triangle)
open WilsonRootNoiseBirth (noiseEnergy coarseLink)
open Mettapedia.Analysis
open Mettapedia.ProbabilityTheory.CutoffAvoidance

/-- Alignment with the retained link, including the loss of mean length. -/
def alignmentCost {n : ℕ} (V : Field n) (U : Field (doubleIndex n)) (l : Link 4 n) : ℝ :=
  1 - pairing (V l) (mean U l)

@[fun_prop] theorem continuous_alignmentCost {n : ℕ} (l : Link 4 n) :
    Continuous (fun p : Field n × Field (doubleIndex n) => alignmentCost p.1 p.2 l) := by
  unfold alignmentCost
  fun_prop

theorem alignmentCost_eq_average {n : ℕ} (V : Field n) (U : Field (doubleIndex n))
    (l : Link 4 n) :
    alignmentCost V U l = (1 / 16 : ℝ) * ∑ ε : Cell 4, potential (path U l ε * (V l)⁻¹) := by
  simp only [alignmentCost, mean, pairing, inner_smul_right, inner_sum]
  have hp (ε : Cell 4) :
      ⟪quaternion (V l), quaternion (path U l ε)⟫_ℝ = 1 - potential (path U l ε * (V l)⁻¹) :=
    pairing_quaternion _ _
  simp_rw [hp]
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

theorem alignmentCost_eq_chords {n : ℕ} (V : Field n) (U : Field (doubleIndex n))
    (l : Link 4 n) :
    alignmentCost V U l =
      (1 / 32 : ℝ) * ∑ ε : Cell 4, ‖quaternion (path U l ε) - quaternion (V l)‖^2 := by
  rw [alignmentCost_eq_average]
  have he (ε : Cell 4) :
      ‖quaternion (path U l ε) - quaternion (V l)‖^2 =
        2 * potential (path U l ε * (V l)⁻¹) := by
    rw [norm_sub_sq_real, norm_quaternion, norm_quaternion, real_inner_comm]
    have h := pairing_quaternion (V l) (path U l ε)
    unfold pairing at h
    linarith only [h]
  simp_rw [he, ← mul_sum]
  ring

theorem alignmentCost_nonneg {n : ℕ} (V : Field n) (U : Field (doubleIndex n)) (l : Link 4 n) :
    0 ≤ alignmentCost V U l := by
  rw [alignmentCost_eq_chords]
  positivity

theorem one_sub_norm_mean_le_alignmentCost {n : ℕ} (V : Field n)
    (U : Field (doubleIndex n)) (l : Link 4 n) :
    1 - ‖mean U l‖ ≤ alignmentCost V U l :=
  sub_le_sub_left ((abs_le.mp (abs_pairing_le _ _)).2) 1

theorem alignmentCost_gauge {n : ℕ} (V : Field n) (U : Field (doubleIndex n))
    (g : StrongCouplingCrossing.Site 4 (doubleIndex n) → SU2) (l : Link 4 n) :
    alignmentCost (WilsonDyadicGeometry.gaugeAct (g ∘ doubleSite) V)
      (WilsonDyadicGeometry.gaugeAct g U) l = alignmentCost V U l := by
  simp only [alignmentCost, SU2WilsonAveragedPaths.mean_gauge, WilsonDyadicGeometry.gaugeAct,
    Function.comp_apply, ← frame_apply, pairing_frame]

private theorem anchor_path {n : ℕ} (U : Field (doubleIndex n)) (l : Link 4 n) :
    path U l (fun _ => 0) = blockField U l := by
  have hoffset : MaxwellAveragedBlock.cellOffset (n := n) (d := 4) (fun _ => 0) = 0 := by
    ext i
    simp [MaxwellAveragedBlock.cellOffset]
  simp [path, SU2WilsonAveragedPaths.connector, SU2WilsonAveragedPaths.directions,
    SU2WilsonAveragedPaths.walk, MaxwellAveragedBlock.cellPoint, hoffset, blockField]

/-- The matched physical stencil and one outgoing row control the actual
rooted displacement. The anchored path is one of the sixteen reads. -/
theorem noiseEnergy_le_alignmentCost {n : ℕ} (V : Field n) (U : Field (doubleIndex n))
    (e : Link 4 (doubleIndex n)) :
    noiseEnergy V U e ≤
      128 * (∑ p ∈ linkNeighborhood e, potential (holonomy (fun i => U (linkAt p i)))) +
        32 * alignmentCost V U (coarseLink e) := by
  let l := coarseLink e
  have htotal := single_le_sum (s := (univ : Finset (Cell 4)))
    (f := fun ε => potential (path U l ε * (V l)⁻¹))
    (fun ε _ => (potential_bounds (path U l ε * (V l)⁻¹)).1) (mem_univ (fun _ => 0))
  rw [anchor_path] at htotal
  have hrow : potential (blockField U l * (V l)⁻¹) ≤ 16 * alignmentCost V U l := by
    rw [alignmentCost_eq_average]
    linarith only [htotal]
  have hcompare : potential (referenceLift (blockField U) e * (referenceLift V e)⁻¹) ≤
      potential (blockField U l * (V l)⁻¹) := by
    unfold referenceLift
    split_ifs
    · rfl
    · simpa only [inv_one, mul_one, potential_one] using (potential_bounds (blockField U l * (V l)⁻¹)).1
  have htriangle := seminorm_triangle length (gaugeFix U e) (referenceLift (blockField U) e)
    (referenceLift V e)
  have hsquare := (sq_le_sq₀ (apply_nonneg length _)
      (add_nonneg (apply_nonneg length _) (apply_nonneg length _))).mpr htriangle
  have hcross := sq_nonneg (length (gaugeFix U e * (referenceLift (blockField U) e)⁻¹) -
    length (referenceLift (blockField U) e * (referenceLift V e)⁻¹))
  have hnoise : noiseEnergy V U e ≤ 2 * (relativeLink U e +
      potential (referenceLift (blockField U) e * (referenceLift V e)⁻¹)) := by
    have hfirst := length_sq_potential (gaugeFix U e * (referenceLift (blockField U) e)⁻¹)
    have hsecond := length_sq_potential (referenceLift (blockField U) e * (referenceLift V e)⁻¹)
    simp only [length_sq_potential] at hsquare
    change potential (gaugeFix U e * (referenceLift V e)⁻¹) ≤ _
    change _ ≤ 2 * (potential (gaugeFix U e * (referenceLift (blockField U) e)⁻¹) + _)
    nlinarith only [hsquare, hcross, hfirst, hsecond]
  have hfine := SU2WilsonAveragedFiniteEnergy.relativeLink_local_curvature_le U e
  linarith only [hrow, hcompare, hnoise, hfine]

/-- Auxiliary good label on the same polynomial plateau as the cell
cutoff. Its argument never divides by the length of the path mean. -/
def alignmentGood {n : ℕ} (δ : ℝ) (V : Field n) (U : Field (doubleIndex n)) (l : Link 4 n) : ℝ :=
  PolynomialCutoff.cutoff ((alignmentCost V U l - δ) / δ)

@[fun_prop] theorem continuous_alignmentGood {n : ℕ} (δ : ℝ) (l : Link 4 n) :
    Continuous (fun p : Field n × Field (doubleIndex n) => alignmentGood δ p.1 p.2 l) :=
  PolynomialCutoff.contDiff_cutoff.continuous.comp
    (((continuous_alignmentCost l).sub continuous_const).div_const δ)

theorem alignmentGood_bounds {n : ℕ} (δ : ℝ) (V : Field n) (U : Field (doubleIndex n))
    (l : Link 4 n) : 0 ≤ alignmentGood δ V U l ∧ alignmentGood δ V U l ≤ 1 :=
  PolynomialCutoff.cutoff_bounds _

theorem alignmentGood_one {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (V : Field n)
    (U : Field (doubleIndex n)) (l : Link 4 n) (h : alignmentCost V U l ≤ δ) :
    alignmentGood δ V U l = 1 :=
  PolynomialCutoff.cutoff_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hδ.le)

theorem alignmentGood_zero {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (V : Field n)
    (U : Field (doubleIndex n)) (l : Link 4 n) (h : 2 * δ ≤ alignmentCost V U l) :
    alignmentGood δ V U l = 0 :=
  PolynomialCutoff.cutoff_of_one_le ((le_div_iff₀ hδ).mpr (by linarith only [h]))

attribute [local irreducible] alignmentCost in
/-- A positive good label and a physical stencil at radius `θ` force a
thermal relative root, with the smaller eight-face reconstruction stencil. -/
theorem noiseEnergy_le_of_alignmentGood {n : ℕ} {θ : ℝ} (hθ : 0 < θ) (V : Field n)
    (U : Field (doubleIndex n)) (e : Link 4 (doubleIndex n))
    (hface : ∀ p ∈ linkNeighborhood e, potential (holonomy (fun i => U (linkAt p i))) ≤ θ^2/2)
    (hgood : 0 < alignmentGood (θ^2/8) V U (coarseLink e)) :
    noiseEnergy V U e ≤ 520 * θ^2 := by
  have hd : alignmentCost V U (coarseLink e) < 2 * (θ^2/8) := by
    apply lt_of_not_ge
    intro h
    rw [alignmentGood_zero (by positivity) V U (coarseLink e) h] at hgood
    exact (lt_irrefl _ hgood)
  have hs : (∑ p ∈ linkNeighborhood e, potential (holonomy (fun i => U (linkAt p i)))) ≤
      8 * (θ^2/2) := calc
    _ ≤ ∑ _p ∈ linkNeighborhood e, θ^2/2 := sum_le_sum hface
    _ = ((linkNeighborhood e).card : ℝ) * (θ^2/2) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_linkNeighborhood_le e) (by positivity)
  linarith only [noiseEnergy_le_alignmentCost V U e, hs, hd.le]

/-- Summing the auxiliary labels keeps any original density, including an
already selected physical sector, exactly unchanged. -/
theorem sum_alignmentLabels_mul {n : ℕ} (δ w : ℝ) (V : Field n)
    (U : Field (doubleIndex n)) (Y : Finset (Link 4 n)) :
    (∑ B ∈ Y.powerset, cutoffLabelWeight Y B (alignmentGood δ V U) * w) = w := by
  rw [← sum_mul, (cutoffLabelScore_moments Y (alignmentGood δ V U) (fun _ => 0)
    (fun _ _ => rfl)).1, one_mul]

section AlignmentScores

open SU2WilsonAveragedNormalizerHessian (UnitCurveJet pathBudget unitCurveJet_path
  unitCurveJet_linkGeodesic sum_pathBudget_sq_le linkGeodesic)

private theorem alignmentCost_curve_deriv {n : ℕ} (V : ℝ → Field n)
    (U : ℝ → Field (doubleIndex n)) (l : Link 4 n) (x : ℝ)
    (a : Link 4 (doubleIndex n) → ℝ) (b : Link 4 n → ℝ)
    (hU : ∀ e, UnitCurveJet (fun t => quaternion (U t e)) x (a e))
    (hV : UnitCurveJet (fun t => quaternion (V t l)) x (b l)) :
    DifferentiableAt ℝ (fun t => alignmentCost (V t) (U t) l) x ∧
      deriv (fun t => alignmentCost (V t) (U t) l) x ^ 2 ≤
        2 * alignmentCost (V x) (U x) l *
          ((1 / 16 : ℝ) * ∑ ε : Cell 4, (pathBudget a l ε + b l)^2) := by
  let Q (ε : Cell 4) (t : ℝ) := quaternion (path (U t) l ε) - quaternion (V t l)
  let J (ε : Cell 4) := unitCurveJet_path U a x hU l ε
  have hP (ε : Cell 4) := ((J ε).smooth.differentiable (by norm_num)).differentiableAt (x := x)
  have hR := (hV.smooth.differentiable (by norm_num)).differentiableAt (x := x)
  have hQ (ε : Cell 4) := hP ε |>.sub hR
  let v (ε : Cell 4) := pathBudget a l ε + b l
  have hv (ε : Cell 4) : ‖deriv (Q ε) x‖ ≤ v ε := by
    change ‖deriv ((fun t => quaternion (path (U t) l ε)) - (fun t => quaternion (V t l))) x‖ ≤ _
    rw [deriv_sub (hP ε) hR]
    exact (norm_sub_le _ _).trans (add_le_add (J ε).speed hV.speed)
  have hh (ε : Cell 4) : HasDerivAt (fun t => ‖Q ε t‖^2)
      (2 * ⟪Q ε x, deriv (Q ε) x⟫_ℝ) x := (hQ ε).hasDerivAt.norm_sq
  have hd : HasDerivAt (fun t => alignmentCost (V t) (U t) l)
      ((1 / 16 : ℝ) * ∑ ε : Cell 4, ⟪Q ε x, deriv (Q ε) x⟫_ℝ) x := by
    have hsum := (HasDerivAt.fun_sum (u := (univ : Finset (Cell 4))) (fun ε _ => hh ε)).const_mul
      (1 / 32 : ℝ)
    simp only [← mul_sum, ← mul_assoc, show (1 / 32 : ℝ) * 2 = 1 / 16 by norm_num] at hsum
    simpa only [alignmentCost_eq_chords, Q] using hsum
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv]
  have hdot : |∑ ε : Cell 4, ⟪Q ε x, deriv (Q ε) x⟫_ℝ| ≤ ∑ ε : Cell 4, ‖Q ε x‖ * v ε :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun ε _ =>
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hv ε) (norm_nonneg _))))
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hdot 2
  rw [sq_abs] at hsq
  have hc := sum_mul_sq_le_sq_mul_sq (univ : Finset (Cell 4)) (fun ε => ‖Q ε x‖) v
  rw [alignmentCost_eq_chords, mul_pow]
  change _ ≤ 2 * ((1/32 : ℝ) * ∑ ε : Cell 4, ‖Q ε x‖^2) * ((1/16 : ℝ) * ∑ ε, (v ε)^2)
  linarith only [mul_le_mul_of_nonneg_left (hsq.trans hc) (sq_nonneg (1/16 : ℝ))]

attribute [local irreducible] alignmentCost in
/-- Binary score of a single outgoing label, with its witness and its
original ordered path velocity budget. -/
theorem alignmentGood_fisher_le {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (V : ℝ → Field n) (U : ℝ → Field (doubleIndex n)) (l : Link 4 n) (x : ℝ)
    (a : Link 4 (doubleIndex n) → ℝ) (b : Link 4 n → ℝ)
    (hU : ∀ e, UnitCurveJet (fun t => quaternion (U t e)) x (a e))
    (hV : UnitCurveJet (fun t => quaternion (V t l)) x (b l)) :
    bernoulliFisher (alignmentGood δ (V x) (U x) l)
      (deriv (fun t => alignmentGood δ (V t) (U t) l) x) ≤
      (25000 / δ) * (if δ < alignmentCost (V x) (U x) l then
        (1 / 16 : ℝ) * ∑ ε : Cell 4, (pathBudget a l ε + b l)^2 else 0) := by
  let d (t : ℝ) := alignmentCost (V t) (U t) l
  let K := (1 / 16 : ℝ) * ∑ ε : Cell 4, (pathBudget a l ε + b l)^2
  change bernoulliFisher _ _ ≤ (25000 / δ) * (if δ < d x then K else 0)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  by_cases hlo : δ < d x
  · rw [ite_eq_left hlo]
    by_cases hhi : 2 * δ ≤ d x
    · rw [alignmentGood_zero hδ (V x) (U x) l hhi]
      simp only [bernoulliFisher, zero_mul, div_zero]
      positivity
    obtain ⟨hd, hdsq⟩ := alignmentCost_curve_deriv V U l x a b hU hV
    have hdsq' : deriv d x ^ 2 ≤ 2 * d x * K := hdsq
    let f (t : ℝ) := (d t - δ) / δ
    have hf : HasDerivAt f (deriv d x / δ) x := (hd.hasDerivAt.sub_const δ).div_const δ
    have hcut := (PolynomialCutoff.contDiff_cutoff.differentiable
      (by norm_num)).differentiableAt.hasDerivAt (x := f x)
    have hder : deriv (fun t => alignmentGood δ (V t) (U t) l) x =
        deriv PolynomialCutoff.cutoff (f x) * (deriv d x / δ) := (hcut.comp x hf).deriv
    have hbound : (deriv d x / δ)^2 ≤ (4 / δ) * K := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hδ)]
      calc
        _ ≤ 2 * d x * K := hdsq'
        _ ≤ (2 * (2 * δ)) * K := mul_le_mul_of_nonneg_right (by linarith only [le_of_not_ge hhi]) hK
        _ = _ := by field_simp; ring
    rw [hder]
    change bernoulliFisher (PolynomialCutoff.cutoff (f x)) _ ≤ _
    calc
      _ = (deriv PolynomialCutoff.cutoff (f x)^2 /
          (PolynomialCutoff.cutoff (f x) * (1 - PolynomialCutoff.cutoff (f x)))) *
            (deriv d x / δ)^2 := by unfold bernoulliFisher; ring
      _ ≤ ((630 : ℝ)^2 / 64) * ((4 / δ) * K) :=
        mul_le_mul (PolynomialCutoff.cutoff_fisher_bound (f x)) hbound (sq_nonneg _) (by norm_num)
      _ ≤ (25000 / δ) * K := by
        rw [← mul_assoc, ← mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hδ.le) hK
  · rw [ite_eq_right hlo, alignmentGood_one hδ (V x) (U x) l (le_of_not_gt hlo)]
    simp [bernoulliFisher]

/-- Simultaneous Lie rotations of all fine and retained links. The score
bound sums the actual path incidences before the volume is quantified. -/
theorem sum_alignmentGood_fisher_le {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (V : Field n) (U : Field (doubleIndex n)) (A : Link 4 (doubleIndex n) → Vector)
    (B : Link 4 n → Vector) :
    (∑ l : Link 4 n, bernoulliFisher (alignmentGood δ V U l)
      (deriv (fun t => alignmentGood δ (fun k => linkGeodesic (V k) (B k) t)
        (fun e => linkGeodesic (U e) (A e) t) l) 0)) ≤
      (25000 / δ) * (257 * (∑ e, ‖A e‖^2) + 2 * ∑ l, ‖B l‖^2) := by
  let a (e : Link 4 (doubleIndex n)) := ‖A e‖
  let b (l : Link 4 n) := ‖B l‖
  have hsum := sum_pathBudget_sq_le a
  have htwo (l : Link 4 n) (ε : Cell 4) :
      (pathBudget a l ε + b l)^2 ≤ 2 * (pathBudget a l ε)^2 + 2 * (b l)^2 := by
    nlinarith only [sq_nonneg (pathBudget a l ε - b l)]
  have hK : (∑ l : Link 4 n, (1 / 16 : ℝ) * ∑ ε : Cell 4, (pathBudget a l ε + b l)^2) ≤
      257 * (∑ e, ‖A e‖^2) + 2 * ∑ l, ‖B l‖^2 := calc
    _ ≤ ∑ l : Link 4 n, (1/16 : ℝ) * ∑ ε : Cell 4,
          (2 * (pathBudget a l ε)^2 + 2 * (b l)^2) :=
      sum_le_sum (fun l _ => mul_le_mul_of_nonneg_left (sum_le_sum (fun ε _ => htwo l ε)) (by norm_num))
    _ = (1/8 : ℝ) * (∑ l : Link 4 n, ∑ ε : Cell 4, (pathBudget a l ε)^2) + 2 * ∑ l, ‖B l‖^2 := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, b]
      ring
    _ ≤ _ := by
      change _ ≤ 2056 * (∑ e, ‖A e‖^2) at hsum
      linarith only [hsum]
  calc
    _ ≤ ∑ l : Link 4 n, (25000 / δ) * ((1 / 16 : ℝ) * ∑ ε : Cell 4, (pathBudget a l ε + b l)^2) := by
      apply sum_le_sum
      intro l _
      have h := alignmentGood_fisher_le hδ
        (fun t k => linkGeodesic (V k) (B k) t) (fun t e => linkGeodesic (U e) (A e) t) l 0 a b
        (fun e => unitCurveJet_linkGeodesic (U e) (A e) 0) (unitCurveJet_linkGeodesic (V l) (B l) 0)
      simp only [linkGeodesic, zero_smul, SU2WilsonCoordinates.expChart_zero, one_mul] at h
      apply h.trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      split_ifs
      · rfl
      · positivity
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hK (by positivity)

/-- The complete auxiliary partition has zero mean log score. Its actual
mass-weighted squared score is bounded also at vanishing label masses. -/
theorem alignmentLabel_score_budget {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (V : Field n) (U : Field (doubleIndex n)) (A : Link 4 (doubleIndex n) → Vector)
    (B : Link 4 n → Vector) :
    let L (l : Link 4 n) (t : ℝ) := alignmentGood δ
      (fun k => linkGeodesic (V k) (B k) t) (fun e => linkGeodesic (U e) (A e) t) l
    let w (Y : Finset (Link 4 n)) (t : ℝ) := cutoffLabelWeight univ Y (fun l => L l t)
    (∑ Y ∈ (univ : Finset (Link 4 n)).powerset, deriv (w Y) 0) = 0 ∧
      (∑ Y ∈ (univ : Finset (Link 4 n)).powerset, (deriv (w Y) 0)^2 / w Y 0) ≤
        (25000 / δ) * (257 * (∑ e, ‖A e‖^2) + 2 * ∑ l, ‖B l‖^2) := by
  intro L w
  let g (l : Link 4 n) := L l 0
  let d (l : Link 4 n) := deriv (L l) 0
  have hg (l : Link 4 n) : g l = alignmentGood δ V U l := by
    simp [g, L, linkGeodesic, SU2WilsonCoordinates.expChart_zero]
  have hd (l : Link 4 n) (h : g l = 0 ∨ g l = 1) : d l = 0 := by
    rcases h with h | h
    · have hmin : IsMinOn (L l) Set.univ (0 : ℝ) := by
        intro t _
        change g l ≤ L l t
        rw [h]
        exact (alignmentGood_bounds _ _ _ l).1
      exact (hmin.isLocalMin (by simp)).deriv_eq_zero
    · have hmax : IsMaxOn (L l) Set.univ (0 : ℝ) := by
        intro t _
        change L l t ≤ g l
        rw [h]
        exact (alignmentGood_bounds _ _ _ l).2
      exact (hmax.isLocalMax (by simp)).deriv_eq_zero
  have hL (l : Link 4 n) : HasDerivAt (L l) (d l) 0 := by
    have h := (alignmentCost_curve_deriv
      (fun t k => linkGeodesic (V k) (B k) t) (fun t e => linkGeodesic (U e) (A e) t) l 0
      (fun e => ‖A e‖) (fun k => ‖B k‖) (fun e => unitCurveJet_linkGeodesic (U e) (A e) 0)
      (unitCurveJet_linkGeodesic (V l) (B l) 0)).1
    exact ((PolynomialCutoff.contDiff_cutoff.differentiable (by norm_num)).differentiableAt.comp 0
      ((h.sub_const δ).div_const δ)).hasDerivAt
  obtain ⟨_, hm, hs⟩ := cutoffLabelScore_moments (univ : Finset (Link 4 n)) g d hd
  have hD (Y : Finset (Link 4 n)) :
      deriv (w Y) 0 = w Y 0 * cutoffLabelScore univ Y g d :=
    (hasDerivAt_cutoffLabelWeight univ Y L d 0 hL hd).deriv
  constructor
  · simpa only [hD] using hm
  · calc
      _ = ∑ Y ∈ (univ : Finset (Link 4 n)).powerset, w Y 0 * cutoffLabelScore univ Y g d ^ 2 := by
        apply sum_congr rfl
        intro Y _
        rw [hD]
        by_cases h : w Y 0 = 0
        · simp [h]
        · field_simp
      _ = ∑ l, bernoulliFisher (g l) (d l) := hs
      _ ≤ _ := by simpa only [hg, d, L] using sum_alignmentGood_fisher_le hδ V U A B

end AlignmentScores

/-- Root coordinates read by a set of outgoing kernel rows. -/
def outgoingSupport (n j : ℕ) (X : Finset (Link 4 n)) : Finset (NoiseIndex n j) :=
  (X.biUnion (meanSupport n)).image (coarsestIndex n j)

lemma card_outgoingSupport_le (n j : ℕ) (X : Finset (Link 4 n)) :
    (outgoingSupport n j X).card ≤ 32*X.card := by
  unfold outgoingSupport
  exact card_image_le.trans (by
    simpa only [Nat.mul_comm] using card_biUnion_le_card_mul X _ 32 (fun l _ => card_meanSupport_le n l))

/-- Positive alignment cost of the selected actual path means. The chord
to the retained link and the kernel's peak-relative cost are both dominated
by this source. -/
def outgoingCost (n j : ℕ) (s : ℝ) (V : Field n) (X : Finset (Link 4 n)) :
    C(NoiseConfig n j, ℝ) :=
  ⟨fun w => s*∑ l ∈ X, alignmentCost V (coarsestField n j (fixedRootMap n j V w)) l,
    by fun_prop⟩

theorem relativeCost_sum_le_outgoingCost {s : ℝ} (hs : 0 ≤ s) (n j : ℕ) (V : Field n)
    (X : Finset (Link 4 n)) (w : NoiseConfig n j) :
    (∑ l ∈ X,relativeKernelCost s (mean (coarsestField n j (fixedRootMap n j V w)) l) (V l)) ≤
      outgoingCost n j s V X w := by
  change _ ≤ s*∑ l ∈ X, (1-pairing (V l) (mean (coarsestField n j (fixedRootMap n j V w)) l))
  rw [mul_sum]
  exact sum_le_sum (fun l _ => WilsonRegionalNormalization.relativeCost_upper_linear hs
    (norm_mean_le _ l) (V l))

theorem chord_sq_le_outgoingCost {s : ℝ} (hs : 0 ≤ s) (n j : ℕ) (V : Field n)
    (X : Finset (Link 4 n)) (w : NoiseConfig n j) :
    (s/2)*∑ l ∈ X, ‖quaternion (V l) - mean (coarsestField n j (fixedRootMap n j V w)) l‖^2 ≤
      outgoingCost n j s V X w := by
  change _ ≤ s*∑ l ∈ X, (1-pairing (V l) (mean (coarsestField n j (fixedRootMap n j V w)) l))
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro l _
  let q := mean (coarsestField n j (fixedRootMap n j V w)) l
  have hq : ‖q‖^2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg q) (by norm_num)).mpr (norm_mean_le _ l)
  have h : ‖quaternion (V l)-q‖^2 ≤ 2*(1-pairing (V l) q) := by
    rw [norm_sub_sq_real,norm_quaternion,pairing]
    linarith only [hq]
  calc
    _ ≤ (s/2)*(2*(1-pairing (V l) q)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by dsimp only [q]; ring

set_option maxHeartbeats 600000 in
/-- Erasing roots outside the selected rows preserves their exact factors.
The sum bound pays shared reads once. -/
theorem outgoingCost_le {s : ℝ} (hs : 0 ≤ s) (n j : ℕ) (V : Field n)
    (X : Finset (Link 4 n)) (w : NoiseConfig n j) :
    outgoingCost n j s V X w ≤ (s/4)*selectedPotential (outgoingSupport n j X) w := by
  let D := X.biUnion (meanSupport n)
  let u : RootConfig n := fun i => if i ∈ D then w (coarsestIndex n j i) else 1
  let U := rootedSection n V u
  have hmean (l : Link 4 n) (hl : l ∈ X) :
      mean (coarsestField n j (fixedRootMap n j V w)) l = mean U l := by
    rw [coarsest_fixedRootMap]
    apply mean_rootedSection_depends
    intro i hi
    exact (ite_eq_left (mem_biUnion.mpr ⟨l,hl,hi⟩) : u i = w (coarsestIndex n j i)).symm
  have h := mul_le_mul_of_nonneg_left (WilsonRegionalNormalization.sum_path_defect_le V U) hs
  rw [rootedDistance_rootedSection] at h
  have hmass : (∑ i, potential (u i)) = selectedPotential (outgoingSupport n j X) w := by
    unfold selectedPotential outgoingSupport
    rw [sum_image (fun a _ b _ hab => coarsestIndex_injective n j hab)]
    simp only [u,apply_ite potential,potential_one,sum_ite_mem,univ_inter,D]
  rw [hmass] at h
  have hpos (l : Link 4 n) : 0 ≤ 1-pairing (V l) (mean U l) := by
    have hp : pairing (V l) (mean U l) ≤ ‖mean U l‖ := (abs_le.mp (abs_pairing_le _ _)).2
    exact sub_nonneg.mpr (hp.trans (norm_mean_le U l))
  change s*(∑ l ∈ X, (1-pairing (V l) (mean (coarsestField n j (fixedRootMap n j V w)) l))) ≤ _
  calc
    _ = s*∑ l ∈ X,(1-pairing (V l) (mean U l)) :=
      congrArg (s*·) (sum_congr rfl (fun l hl => by rw [hmean l hl]))
    _ ≤ s*∑ l : Link 4 n,(1-pairing (V l) (mean U l)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun l _ _ => hpos l)) hs
    _ ≤ _ := h.trans_eq (by ring)

/-- Fractional rooted sources retain the sum of the same per-root
entropies, including their spatial boundary costs. -/
theorem pinned_weighted_root_source {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (n j : ℕ) (V : Field n) (P S : Finset (NoiseIndex n j)) (b : NoiseConfig n j)
    (a : NoiseIndex n j → ℝ) (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1) :
    (∫ w,Real.exp (∑ i ∈ S,a i*(β*curvedNoiseSourceRate α j*potential (w i)))
      ∂pinnedLaw n j β α V P b) ≤
        Real.exp (∑ i ∈ S,a i*localNoiseEntropy n j β α V P b i) := by
  let μ := pinnedLaw n j β α V P b
  let f (i : NoiseIndex n j) (w : NoiseConfig n j) := β*curvedNoiseSourceRate α j*potential (w i)
  apply (Mettapedia.ProbabilityTheory.FiniteExponentialSources.fractional_source μ S f _ a
    (fun i => (show Continuous (f i) by fun_prop).measurable) ha ha'
    (fun T _ => integrable_continuous_fun μ (by fun_prop)) ?_).2
  intro T _
  simpa only [f,←mul_sum,selectedPotential] using
    pinned_local_exponential_moment_with_boundary hα hβ n j V P T b

/-- Exact conditional moment as a continuous function of the prescribed
held values. Both partitions keep the identical normalized history. -/
def pinnedOutgoingMoment (n j : ℕ) (β α t : ℝ) (V : Field n)
    (P : Finset (NoiseIndex n j)) (X : Finset (Link 4 n)) : C(NoiseConfig n j, ℝ) :=
  weightedProject volume (fixedWeight n j β α V) (fixedWeight_pos n j β α V) P
    ⟨fun w => Real.exp (t*outgoingCost n j (α*β) V X w), by fun_prop⟩

theorem pinnedProjection_eq_integral (n j : ℕ) (β α : ℝ) (V : Field n)
    (P : Finset (NoiseIndex n j)) (b : NoiseConfig n j) (F : C(NoiseConfig n j,ℝ)) :
    weightedProject volume (fixedWeight n j β α V) (fixedWeight_pos n j β α V) P F b =
      ∫ w,F w ∂pinnedLaw n j β α V P b := by
  rw [integral_pinnedLaw n j β α V P b F F.continuous.measurable]
  change (WilsonPinnedIntegral.average volume P (fixedWeight n j β α V * F) b) /
    WilsonPinnedIntegral.average volume P (fixedWeight n j β α V) b = _
  simp only [WilsonPinnedIntegral.average_apply,ContinuousMap.mul_apply,WilsonPinnedIntegral.integral_pin]
  rw [WilsonPinnedIntegral.integral_pin volume P b (fun w => fixedWeight n j β α V w*F w)]

theorem pinnedOutgoingMoment_eq_integral (n j : ℕ) (β α t : ℝ) (V : Field n)
    (P : Finset (NoiseIndex n j)) (X : Finset (Link 4 n)) (b : NoiseConfig n j) :
    pinnedOutgoingMoment n j β α t V P X b =
      ∫ w,Real.exp (t*outgoingCost n j (α*β) V X w) ∂pinnedLaw n j β α V P b :=
  pinnedProjection_eq_integral n j β α V P b _

private theorem pinnedMarkedCost_le {α β t A : ℝ} (ht : 0 ≤ t) (n j : ℕ)
    (V : Field n) (P : Finset (NoiseIndex n j)) (X : Finset (Link 4 n))
    (b : NoiseConfig n j) (M : C(NoiseConfig n j, ℝ)) (hM : ∀ w, M w ≤ 1)
    (hbad : ∀ w, M w ≠ 0 → A ≤ outgoingCost n j (α*β) V X w) :
    weightedProject volume (fixedWeight n j β α V) (fixedWeight_pos n j β α V) P M b ≤
      Real.exp (-t*A)*pinnedOutgoingMoment n j β α t V P X b := by
  let μ := pinnedLaw n j β α V P b
  let E (w : NoiseConfig n j) := Real.exp (t*outgoingCost n j (α*β) V X w)
  have h (w : NoiseConfig n j) : M w ≤ Real.exp (-t*A)*E w := by
    by_cases hw : M w = 0
    · rw [hw]; positivity
    refine (hM w).trans ?_
    dsimp only [E]
    rw [← Real.exp_add]
    exact Real.one_le_exp (by linarith only [mul_le_mul_of_nonneg_left (hbad w hw) ht])
  rw [pinnedProjection_eq_integral, pinnedOutgoingMoment_eq_integral, ← integral_const_mul]
  exact integral_mono (μ := μ) (integrable_continuous_fun μ M.continuous)
    ((integrable_continuous_fun μ (show Continuous E by unfold E; fun_prop)).const_mul _) h

/-- A cutoff requiring the squared mismatch on every marked row pays an
explicit price against the same normalized outgoing source. -/
theorem pinnedMarkedChords_le {α β t δ : ℝ} (hs : 0 ≤ α*β) (ht : 0 ≤ t) (hδ : 0 ≤ δ)
    (n j : ℕ) (V : Field n) (P : Finset (NoiseIndex n j)) (X : Finset (Link 4 n))
    (b : NoiseConfig n j) (M : C(NoiseConfig n j,ℝ)) (hM : ∀ w, M w ∈ Set.Icc (0:ℝ) 1)
    (hbad : ∀ w, M w ≠ 0 → ∀ l ∈ X,
      δ ≤ ‖quaternion (V l) - mean (coarsestField n j (fixedRootMap n j V w)) l‖) :
    weightedProject volume (fixedWeight n j β α V) (fixedWeight_pos n j β α V) P M b ≤
      Real.exp (-t*(α*β/2*δ^2*X.card))*pinnedOutgoingMoment n j β α t V P X b := by
  apply pinnedMarkedCost_le ht n j V P X b M (fun w => (hM w).2)
  intro w hw
  have hsum : δ^2*X.card ≤
      ∑ l ∈ X,‖quaternion (V l)-mean (coarsestField n j (fixedRootMap n j V w)) l‖^2 := by
    have h := sum_le_sum (s := X) (fun l hl => (sq_le_sq₀ hδ (norm_nonneg _)).mpr (hbad w hw l hl))
    simpa only [sum_const,nsmul_eq_mul,mul_comm (X.card:ℝ)] using h
  apply le_trans _ (chord_sq_le_outgoingCost hs n j V X w)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ α*β/2)

attribute [local irreducible] alignmentCost in
/-- The literal auxiliary bad product under the original pinned Haar law.
The source cost is the same normalized cost used for the chord test. -/
theorem pinnedAlignmentBad_le {α β t δ : ℝ} (hs : 0 ≤ α*β) (ht : 0 ≤ t) (hδ : 0 < δ)
    (n j : ℕ) (V : Field n) (P : Finset (NoiseIndex n j)) (X : Finset (Link 4 n))
    (b : NoiseConfig n j) :
    (∫ w, ∏ l ∈ X, (1 - alignmentGood δ V (coarsestField n j (fixedRootMap n j V w)) l)
      ∂pinnedLaw n j β α V P b) ≤
      Real.exp (-t*(α*β*δ*X.card))*pinnedOutgoingMoment n j β α t V P X b := by
  let F (w : NoiseConfig n j) := coarsestField n j (fixedRootMap n j V w)
  let M : C(NoiseConfig n j, ℝ) := ⟨fun w => ∏ l ∈ X, (1 - alignmentGood δ V (F w) l), by
    dsimp only [F]
    fun_prop⟩
  change (∫ w, M w ∂pinnedLaw n j β α V P b) ≤ _
  rw [← pinnedProjection_eq_integral]
  have hM (w : NoiseConfig n j) : M w ≤ 1 :=
    prod_le_one₀ (fun l _ => sub_nonneg.mpr (alignmentGood_bounds δ V (F w) l).2)
      (fun l _ => sub_le_self _ (alignmentGood_bounds δ V (F w) l).1)
  apply pinnedMarkedCost_le ht n j V P X b M hM
  intro w hw
  have hall (l : Link 4 n) (hl : l ∈ X) : δ ≤ alignmentCost V (F w) l := by
    by_contra! h
    apply hw
    exact prod_eq_zero hl (sub_eq_zero.mpr (alignmentGood_one hδ V (F w) l h.le).symm)
  have hsum := sum_le_sum (s := X) hall
  change α*β*δ*X.card ≤ (α*β)*(∑ l ∈ X, alignmentCost V (F w) l)
  simpa only [sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm (X.card : ℝ) δ] using
    mul_le_mul_of_nonneg_left hsum hs

/-- The outgoing source is bounded under the literal pinned Haar law for
arbitrary retained fields and held data. The mark strength is proportional
to the allowed rooted source rate. -/
theorem pinnedOutgoingMoment_le {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (n j : ℕ) (ht : 0 ≤ t) (ht' : α*t ≤ 4*curvedNoiseSourceRate α j)
    (V : Field n) (P : Finset (NoiseIndex n j)) (X : Finset (Link 4 n))
    (b : NoiseConfig n j) :
    pinnedOutgoingMoment n j β α t V P X b ≤ Real.exp
      ((α*t/(4*curvedNoiseSourceRate α j)) *
        ∑ i ∈ outgoingSupport n j X, localNoiseEntropy n j β α V P b i) := by
  let μ := pinnedLaw n j β α V P b
  let a := α*t/(4*curvedNoiseSourceRate α j)
  let S := outgoingSupport n j X
  have ha : 0 ≤ a := by dsimp only [a]; positivity [curvedNoiseSourceRate_pos hα j]
  have ha' : a ≤ 1 := (div_le_one (by positivity [curvedNoiseSourceRate_pos hα j])).mpr ht'
  have he : a*(β*curvedNoiseSourceRate α j)=t*(α*β/4) := by
    dsimp only [a]
    field_simp [(curvedNoiseSourceRate_pos hα j).ne']
  have hwise (w : NoiseConfig n j) : Real.exp (t*outgoingCost n j (α*β) V X w) ≤
      Real.exp (∑ i ∈ S,a*(β*curvedNoiseSourceRate α j*potential (w i))) := by
    apply Real.exp_le_exp.mpr
    simp only [←mul_assoc,he,←mul_sum]
    have h := mul_le_mul_of_nonneg_left (outgoingCost_le (s := α*β) (by positivity) n j V X w) ht
    simpa only [mul_assoc,selectedPotential,S] using h
  rw [pinnedOutgoingMoment_eq_integral]
  refine (integral_mono (μ := μ) (integrable_continuous_fun μ (by fun_prop))
    (integrable_continuous_fun μ (by fun_prop)) hwise).trans ?_
  simpa only [←mul_sum] using
    pinned_weighted_root_source hα hβ n j V P S b (fun _ => a) (fun _ => ha) (fun _ => ha')

private def pinKernel (n j : ℕ) (α : ℝ) (P : Finset (NoiseIndex n j))
    (k i : NoiseIndex n j) : ℝ :=
  if i ∈ P then Real.exp (-(curvedShellSpatialRate α j)*dist (origin n j k) (origin n j i)) else 0

/-- Total weight transferred to a given pin by all the marked regions.
Each region may hold a distinct set of links. -/
def outgoingPinLoad {ι : Type*} (n j : ℕ) (α : ℝ) (F : Finset ι)
    (P : ι → Finset (NoiseIndex n j)) (X : ι → Finset (Link 4 n)) (i : NoiseIndex n j) : ℝ :=
  ∑ r ∈ F, ∑ k ∈ outgoingSupport n j (X r), pinKernel n j α (P r) k i

private lemma outgoingPinLoad_nonneg {ι : Type*} (n j : ℕ) (α : ℝ) (F : Finset ι)
    (P : ι → Finset (NoiseIndex n j)) (X : ι → Finset (Link 4 n)) (i : NoiseIndex n j) :
    0 ≤ outgoingPinLoad n j α F P X i := by
  apply sum_nonneg
  intro r _
  apply sum_nonneg
  intro k _
  unfold pinKernel
  split_ifs <;> positivity

private lemma sum_outgoingSupport_le (n j : ℕ) (X : Finset (Link 4 n))
    (f : NoiseIndex n j → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ k ∈ outgoingSupport n j X, f k) ≤
      ∑ l ∈ X, ∑ k ∈ meanSupport n l, f (coarsestIndex n j k) := by
  unfold outgoingSupport
  rw [sum_image (fun a _ b _ hab => coarsestIndex_injective n j hab)]
  have he (l : Link 4 n) : (∑ k ∈ meanSupport n l,f (coarsestIndex n j k)) =
      ∑ k,if k ∈ meanSupport n l then f (coarsestIndex n j k) else 0 := by
    simp only [sum_ite_mem,univ_inter]
  simp_rw [he]
  rw [sum_comm (s := X)]
  have hleft : (∑ k ∈ X.biUnion (meanSupport n),f (coarsestIndex n j k)) =
      ∑ k, if k ∈ X.biUnion (meanSupport n) then f (coarsestIndex n j k) else 0 := by
    simp only [sum_ite_mem,univ_inter]
  rw [hleft]
  apply sum_le_sum
  intro k _
  split_ifs with hk
  · obtain ⟨l,hl,hkl⟩ := mem_biUnion.mp hk
    have h := single_le_sum (f := fun l => if k ∈ meanSupport n l then f (coarsestIndex n j k) else 0)
      (fun l _ => by split_ifs <;> first | exact hf _ | exact le_rfl) hl
    simpa only [ite_eq_left hkl] using h
  · exact sum_nonneg (fun l _ => by split_ifs <;> first | exact hf _ | exact le_rfl)

/-- Distinct outgoing rows give a uniform column budget, even if the
regional integration domains and their held sets overlap. -/
theorem outgoingPinLoad_le {ι : Type*} {α : ℝ} (hα : 0 < α) (n j : ℕ)
    (F : Finset ι) (P : ι → Finset (NoiseIndex n j)) (X : ι → Finset (Link 4 n))
    (hX : (↑F : Set ι).PairwiseDisjoint X) (i : NoiseIndex n j) :
    outgoingPinLoad n j α F P X i ≤
      2*((noiseMultiplicity j:ℝ)*exponentialVolumeBound 4 (curvedShellSpatialRate α j)) := by
  let e (k : NoiseIndex n j) := Real.exp (-(curvedShellSpatialRate α j)*dist (origin n j k) (origin n j i))
  have h (r : ι) (k : NoiseIndex n j) : pinKernel n j α (P r) k i ≤ e k := by
    unfold pinKernel e
    split_ifs
    · exact le_rfl
    · positivity
  have he (k : NoiseIndex n j) : 0 ≤ e k := (Real.exp_pos _).le
  have hroots : (∑ k, e (coarsestIndex n j k)) ≤ ∑ k, e k := by
    rw [← sum_image (s := (univ : Finset (SU2WilsonAveragedRooted.RootIndex n)))
      (f := e) (g := coarsestIndex n j) (fun a _ b _ hab => coarsestIndex_injective n j hab)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => he k)
  have hcol : (∑ k, e k) ≤ (noiseMultiplicity j:ℝ)*
      exponentialVolumeBound 4 (curvedShellSpatialRate α j) := by
    simpa only [e,dist_comm] using sum_exp_origins (curvedShellSpatialRate_pos hα j) n j (origin n j i)
  calc
    _ ≤ ∑ r ∈ F, ∑ k ∈ outgoingSupport n j (X r), e k :=
      sum_le_sum (fun r _ => sum_le_sum (fun k _ => h r k))
    _ ≤ ∑ r ∈ F, ∑ l ∈ X r, ∑ k ∈ meanSupport n l, e (coarsestIndex n j k) :=
      sum_le_sum (fun r _ => sum_outgoingSupport_le n j (X r) e he)
    _ = ∑ l ∈ F.biUnion X, ∑ k ∈ meanSupport n l, e (coarsestIndex n j k) :=
      (sum_biUnion hX).symm
    _ ≤ ∑ l : Link 4 n, ∑ k ∈ meanSupport n l, e (coarsestIndex n j k) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun l _ _ => sum_nonneg (fun k _ => he _))
    _ ≤ 2*∑ k, e (coarsestIndex n j k) := meanSupport_sum_le n _ (fun k => he _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hroots.trans hcol) (by norm_num)

/-- The source weights paid by the exterior law, in units of its
available rooted source strength. -/
def outgoingPinWeights {ι : Type*} (n j : ℕ) (α a : ℝ) (F : Finset ι)
    (P : ι → Finset (NoiseIndex n j)) (X : ι → Finset (Link 4 n)) (i : NoiseIndex n j) : ℝ :=
  (2*a*upperCostFactor α/curvedNoiseSourceRate α j) * outgoingPinLoad n j α F P X i

private lemma outgoingPinWeights_half {ι : Type*} {α a : ℝ} (hα : 0 < α) (ha : 0 ≤ a)
    (n j : ℕ) (F : Finset ι) (P : ι → Finset (NoiseIndex n j)) (X : ι → Finset (Link 4 n))
    (hX : (↑F : Set ι).PairwiseDisjoint X)
    (hsize : 8*a*upperCostFactor α*((noiseMultiplicity j:ℝ)*
      exponentialVolumeBound 4 (curvedShellSpatialRate α j)) ≤ curvedNoiseSourceRate α j)
    (i : NoiseIndex n j) : outgoingPinWeights n j α a F P X i ≤ 1/2 := by
  have hσ := curvedNoiseSourceRate_pos hα j
  have hC := upperCostFactor_pos hα.le
  unfold outgoingPinWeights
  refine (mul_le_mul_of_nonneg_left (outgoingPinLoad_le hα n j F P X hX i) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ hσ]
  nlinarith only [hsize]

private lemma outgoingEntropy_sum_eq {ι : Type*} {α : ℝ} (hα : 0 < α) (n j : ℕ) (β a : ℝ)
    (V : Field n) (F : Finset ι) (P : ι → Finset (NoiseIndex n j)) (X : ι → Finset (Link 4 n))
    (b : NoiseConfig n j) :
    (∑ r ∈ F,a*∑ k ∈ outgoingSupport n j (X r),localNoiseEntropy n j β α V (P r) b k) =
      a*(∑ r ∈ F,∑ k ∈ outgoingSupport n j (X r),localNoiseEntropy n j β α V ∅ 1 k) +
        ∑ i, outgoingPinWeights n j α a F P X i*(β*curvedNoiseSourceRate α j*potential (b i)) := by
  have h (r : ι) (k : NoiseIndex n j) :
      localNoiseEntropy n j β α V (P r) b k = localNoiseEntropy n j β α V ∅ 1 k +
        (2*β*upperCostFactor α)*∑ i, pinKernel n j α (P r) k i*potential (b i) :=
    localNoiseEntropy_eq_add_pins n j β α V (P r) b k
  have hσ := curvedNoiseSourceRate_pos hα j
  simp only [h,sum_add_distrib,←mul_sum,mul_add]
  congr 1
  calc
    _ = (a*(2*β*upperCostFactor α)) *
        ∑ r ∈ F, ∑ k ∈ outgoingSupport n j (X r), ∑ i, pinKernel n j α (P r) k i*potential (b i) := by
      simp only [mul_assoc]
    _ = (a*(2*β*upperCostFactor α)) * ∑ i,outgoingPinLoad n j α F P X i*potential (b i) := by
      congr 1
      simp only [outgoingPinLoad,sum_mul]
      have hswap (r : ι) :
          (∑ k ∈ outgoingSupport n j (X r),∑ i,pinKernel n j α (P r) k i*potential (b i)) =
            ∑ i,∑ k ∈ outgoingSupport n j (X r),pinKernel n j α (P r) k i*potential (b i) := sum_comm
      simp only [hswap]
      rw [sum_comm (s := F)]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      unfold outgoingPinWeights
      field_simp [hσ.ne']

/-- Products of the actual regional outgoing moments can be integrated
against the original full Haar posterior. The source rate only pays the
column load of selected rows. It is independent of the number of regions
and allows overlap among their held sets. -/
theorem fixedLaw_marked_outgoingMoments_le {ι : Type*} {α β a : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (ha : 0 ≤ a) (ha' : a ≤ 1) (n j : ℕ) (V : Field n)
    (F : Finset ι) (P : ι → Finset (NoiseIndex n j)) (X : ι → Finset (Link 4 n))
    (hX : (↑F : Set ι).PairwiseDisjoint X)
    (hsize : 8*a*upperCostFactor α*((noiseMultiplicity j:ℝ)*
      exponentialVolumeBound 4 (curvedShellSpatialRate α j)) ≤ curvedNoiseSourceRate α j)
    (M : NoiseConfig n j → ℝ) (hMm : Measurable M) (hM : ∀ w, M w ∈ Set.Icc (0:ℝ) 1) :
    let μ := fixedLaw n j β α V
    let t := 4*curvedNoiseSourceRate α j*a/α
    let h₀ := localNoiseEntropy n j β α V ∅ 1
    (∫ b,M b*(∏ r ∈ F,pinnedOutgoingMoment n j β α t V (P r) (X r) b) ∂μ) ≤
      Real.sqrt (∫ b,M b ∂μ) * Real.exp
        (a*(∑ r ∈ F,∑ k ∈ outgoingSupport n j (X r),h₀ k) +
          ∑ i,outgoingPinWeights n j α a F P X i*h₀ i) := by
  intro μ t h₀
  let w := outgoingPinWeights n j α a F P X
  let hA := a*(∑ r ∈ F,∑ k ∈ outgoingSupport n j (X r),h₀ k)
  let f (i : NoiseIndex n j) (b : NoiseConfig n j) := β*curvedNoiseSourceRate α j*potential (b i)
  have hC := upperCostFactor_pos hα.le
  have hσ := curvedNoiseSourceRate_pos hα j
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hrate : α*t = 4*curvedNoiseSourceRate α j*a := by dsimp only [t]; field_simp [hα.ne']
  have hfrac : α*t/(4*curvedNoiseSourceRate α j) = a := by rw [hrate]; field_simp [hσ.ne']
  have hw (i : NoiseIndex n j) : 0 ≤ w i := by
    unfold w outgoingPinWeights
    exact mul_nonneg (by positivity) (outgoingPinLoad_nonneg n j α F P X i)
  have hw' := outgoingPinWeights_half hα ha n j F P X hX hsize
  have hb (b : NoiseConfig n j) : (∏ r ∈ F,pinnedOutgoingMoment n j β α t V (P r) (X r) b) ≤
      Real.exp hA * Real.exp (∑ i,w i*f i b) := by
    have hR (r : ι) : 0 ≤ pinnedOutgoingMoment n j β α t V (P r) (X r) b := by
      rw [pinnedOutgoingMoment_eq_integral]
      exact integral_nonneg (fun _ => (Real.exp_pos _).le)
    have hR' (r : ι) := pinnedOutgoingMoment_le hα hβ n j ht
      (by rw [hrate]; exact mul_le_of_le_one_right (by positivity) ha') V (P r) (X r) b
    simp only [hfrac] at hR'
    refine (prod_le_prod₀ (fun r _ => hR r) (fun r _ => hR' r)).trans_eq ?_
    rw [←Real.exp_sum,←Real.exp_add,outgoingEntropy_sum_eq hα]
  have hi (T : Finset (NoiseIndex n j)) : Integrable (fun b => Real.exp (∑ i ∈ T,f i b)) μ :=
    integrable_continuous_fun μ (by fun_prop)
  have hm (T : Finset (NoiseIndex n j)) :
      (∫ b,Real.exp (∑ i ∈ T,f i b) ∂μ) ≤ Real.exp (∑ i ∈ T,h₀ i) := by
    simpa only [f,h₀,μ,←mul_sum,selectedPotential,pinnedLaw_empty] using
      pinned_local_exponential_moment_with_boundary hα hβ n j V ∅ T 1
  have hpay := Mettapedia.ProbabilityTheory.FiniteExponentialSources.integral_mul_fractional_source_le
    μ univ f h₀ w M (fun i => (show Continuous (f i) by fun_prop).measurable)
      hw hw' hMm hM (fun T _ => hi T) (fun T _ => hm T)
  have hMmul (G : NoiseConfig n j → ℝ) (hG : Continuous G) : Integrable (fun b => M b*G b) μ := by
    have h := integrable_continuous_fun μ hG.norm
    apply h.mono' (hMm.mul hG.measurable).aestronglyMeasurable
    exact ae_of_all _ (fun b => by
      change ‖M b*G b‖ ≤ ‖G b‖
      rw [norm_mul,Real.norm_of_nonneg (hM b).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hM b).2)
  have hleft := hMmul (fun b => ∏ r ∈ F,pinnedOutgoingMoment n j β α t V (P r) (X r) b) (by fun_prop)
  have hright := hMmul (fun b => Real.exp hA * Real.exp (∑ i,w i*f i b)) (by fun_prop)
  refine (integral_mono hleft hright (fun b => mul_le_mul_of_nonneg_left (hb b) (hM b).1)).trans ?_
  simp_rw [show ∀ b, M b*(Real.exp hA*Real.exp (∑ i,w i*f i b)) =
    Real.exp hA*(M b*Real.exp (∑ i,w i*f i b)) from fun b => by ring]
  rw [integral_const_mul,Real.exp_add]
  calc
    _ ≤ Real.exp hA*(Real.sqrt (∫ b,M b ∂μ)*Real.exp (∑ i,w i*h₀ i)) :=
      mul_le_mul_of_nonneg_left hpay (Real.exp_pos _).le
    _ = _ := by ring

end Mettapedia.QuantumTheory.YangMills.WilsonOutgoingBoundarySource
