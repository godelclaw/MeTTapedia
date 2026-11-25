/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonMatchedCollar
import Mettapedia.QuantumTheory.YangMills.WilsonKernelConditionalCoercivity
import Mettapedia.QuantumTheory.YangMills.WilsonKernelSourcedCore
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRooted

/-!
# Outgoing kernel cost on a rooted Haar fiber

The normalized kernel cost of a trial controls part of the cost of a
configuration in the same fiber. The displacement is charged in the exact
sum of rooted one-link Wilson potentials. The varying center of a sample
can be zero.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Quaternion InnerProductSpace
open Finset MeasureTheory

namespace Mettapedia.QuantumTheory.YangMills.WilsonErasureReference

open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel
open SU2WilsonAveragedRooted
open SU2WilsonAveragedBlock (Field)
open SU2WilsonBlockIntegration (potential)
open SU2WilsonAveragedNormalizer SU2WilsonAveragedPaths SU2WilsonAveragedClassical
open WilsonKernelConditionalCoercivity
open WilsonKernelSourcedCore (outgoingRows)
open WilsonGeneratedPeak (distanceCost distanceCost_update integral_exp_distanceCost)
open WilsonMatchedCollar (referenceRegionalWeight referenceRegionalWeight_pos)
open WilsonKineticWinding (integerEnergy)
open MaxwellAveragedBlock (cellPoint Cell)

private lemma angular_chord (v : SU2) (q : ℍ) :
    ‖q - ‖q‖ • quaternion v‖ ^ 2 = 2 * ‖q‖ * (‖q‖ - pairing v q) := by
  unfold pairing
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q),
    norm_quaternion, mul_one, real_inner_smul_right, real_inner_comm (quaternion v) q]
  ring

/-- A lower bound `1/2` on the trial center length suffices for an angular
comparison on the whole closed unit ball of sample centers. -/
theorem angular_cost_compare (v : SU2) {q w : ℍ} (hq : ‖q‖ ≤ 1)
    (hw : (1 / 2 : ℝ) ≤ ‖w‖) :
    ‖w‖ - pairing v w ≤ 4 * (‖q‖ - pairing v q) + 8 * ‖q - w‖ ^ 2 := by
  have hq₀ : 0 ≤ ‖q‖ - pairing v q :=
    sub_nonneg.mpr (abs_le.mp (abs_pairing_le v q)).2
  have hw₀ : 0 ≤ ‖w‖ - pairing v w :=
    sub_nonneg.mpr (abs_le.mp (abs_pairing_le v w)).2
  have hscale : ‖‖q‖ • quaternion v - ‖w‖ • quaternion v‖ ≤ ‖q - w‖ := by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, norm_quaternion, mul_one]
    exact abs_norm_sub_norm_le q w
  have htri : ‖w - ‖w‖ • quaternion v‖ ≤ ‖q - ‖q‖ • quaternion v‖ + 2 * ‖q - w‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub w q (‖w‖ • quaternion v)
    rw [norm_sub_rev w q] at h
    linarith only [h, norm_sub_le_norm_sub_add_norm_sub q
      (‖q‖ • quaternion v) (‖w‖ • quaternion v), hscale]
  have hsquare := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have htwo : (‖q - ‖q‖ • quaternion v‖ + 2 * ‖q - w‖) ^ 2 ≤
      2 * ‖q - ‖q‖ • quaternion v‖ ^ 2 + 8 * ‖q - w‖ ^ 2 := by
    nlinarith only [sq_nonneg (‖q - ‖q‖ • quaternion v‖ - 2 * ‖q - w‖)]
  rw [angular_chord v w] at hsquare
  rw [angular_chord v q] at htwo
  nlinarith only [hsquare, htwo, mul_le_mul_of_nonneg_right hw hw₀,
    mul_le_mul_of_nonneg_right hq hq₀]

/-- The comparison includes the Haar normalizer, with its radial correction
paid only at the trial. -/
theorem kernel_cost_compare {s : ℝ} (hs : 0 ≤ s) (v : SU2) {q w : ℍ}
    (hq : ‖q‖ ≤ 1) (hw : (1 / 2 : ℝ) ≤ ‖w‖) (hw₁ : ‖w‖ ≤ 1) :
    relativeKernelCost s w v ≤ 4 * relativeKernelCost s q v +
      8 * s * ‖q - w‖ ^ 2 + 16 * (1 - ‖w‖) := by
  have h := mul_le_mul_of_nonneg_left (angular_cost_compare v hq hw) hs
  rw [relativeKernelCost_eq, relativeKernelCost_eq]
  nlinarith only [h, radialRemainder_nonneg hs hq, radialRemainder_le hs hw hw₁]

private lemma mean_chord_sq_le (n : ℕ) (V : Field n) (u w : RootConfig n) (l : Link 4 n) :
    let U := rootedSection n V u
    let W := rootedSection n V w
    let d (e : Link 4 (doubleIndex n)) := ‖quaternion (U e) - quaternion (W e)‖
    ‖mean U l - mean W l‖ ^ 2 ≤ (1 / 8 : ℝ) * ∑ ε : Cell 4,
      (d (cellPoint l.1 ε, l.2) ^ 2 + d (cellPoint l.1 ε + step l.2, l.2) ^ 2) := by
  intro U W d
  let f (ε : Cell 4) := d (cellPoint l.1 ε, l.2) + d (cellPoint l.1 ε + step l.2, l.2)
  have hn : ‖mean U l - mean W l‖ ≤ (1 / 16 : ℝ) * ∑ ε, f ε := by
    exact WilsonRegionalMinimum.mean_rooted_modulus n V u w l
  have hcs := sq_sum_le_card_mul_sum_sq (s := univ) (f := f)
  have hcard : #(univ : Finset (Cell 4)) = 16 := by
    simp [MaxwellAveragedBlock.Cell]
  rw [hcard] at hcs
  norm_num at hcs
  have hsum : (∑ ε, f ε ^ 2) ≤ 2 * ∑ ε : Cell 4,
      (d (cellPoint l.1 ε, l.2) ^ 2 + d (cellPoint l.1 ε + step l.2, l.2) ^ 2) := by
    rw [mul_sum]
    apply sum_le_sum
    intro ε _
    dsimp only [f]
    nlinarith only [sq_nonneg (d (cellPoint l.1 ε, l.2) - d (cellPoint l.1 ε + step l.2, l.2))]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hn 2, hcs, hsum]

/-- Summing the squared center displacements costs at most half the sum
of the rooted one-link Wilson potentials. -/
theorem mean_chord_budget (n : ℕ) (V : Field n) (u w : RootConfig n) :
    (∑ l : Link 4 n, ‖mean (rootedSection n V u) l - mean (rootedSection n V w) l‖ ^ 2) ≤
      (1 / 2 : ℝ) * ∑ i, potential (u i * (w i)⁻¹) := by
  let d (e : Link 4 (doubleIndex n)) :=
    ‖quaternion (rootedSection n V u e) - quaternion (rootedSection n V w e)‖ ^ 2
  calc
    _ ≤ ∑ l : Link 4 n, (1 / 8 : ℝ) * ∑ ε : Cell 4,
        (d (cellPoint l.1 ε, l.2) + d (cellPoint l.1 ε + step l.2, l.2)) :=
      sum_le_sum fun l _ ↦ mean_chord_sq_le n V u w l
    _ = _ := by
      rw [← mul_sum, SU2WilsonAveragedRooted.sum_cells_pair]
      change (1 / 8 : ℝ) * (2 * ∑ e, d e) = _
      have hd : (∑ e, d e) = 2 * ∑ i, potential (u i * (w i)⁻¹) := rooted_square_sum n V u w
      rw [hd]
      ring

/-- Keep only the actual kernel rows that can change on the rooted fiber. -/
def outgoingCost (n : ℕ) (s : ℝ) (V : Field n) (D : Finset (RootIndex n))
    (U : Field (doubleIndex n)) : ℝ :=
  ∑ l ∈ outgoingRows n D, relativeKernelCost s (mean U l) (V l)

/-- At the frozen width `4 * β`, the outgoing cost of the trial is paid
by the sample cost and a rooted displacement with coefficient `16 * β`. -/
theorem outgoing_cost_compare (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) (V : Field n)
    (D : Finset (RootIndex n)) (u w : RootConfig n)
    (hw : ∀ l ∈ outgoingRows n D, (1 / 2 : ℝ) ≤ ‖mean (rootedSection n V w) l‖) :
    let U := rootedSection n V u
    let W := rootedSection n V w
    outgoingCost n (4 * β) V D W ≤ 4 * outgoingCost n (4 * β) V D U +
      16 * β * distanceCost u w + 16 * ∑ l ∈ outgoingRows n D, (1 - ‖mean W l‖) := by
  intro U W
  have hs : 0 ≤ 4 * β := by positivity
  have h := sum_le_sum fun l hl ↦ kernel_cost_compare hs (V l)
    (norm_mean_le U l) (hw l hl) (norm_mean_le W l)
  change outgoingCost n (4 * β) V D W ≤ ∑ l ∈ outgoingRows n D,
    (4 * relativeKernelCost (4 * β) (mean U l) (V l) +
      8 * (4 * β) * ‖mean U l - mean W l‖ ^ 2 + 16 * (1 - ‖mean W l‖)) at h
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at h
  have hb : (∑ l ∈ outgoingRows n D, ‖mean U l - mean W l‖ ^ 2) ≤
      (1 / 2 : ℝ) * distanceCost u w :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun l _ _ ↦ sq_nonneg _)).trans
      (mean_chord_budget n V u w)
  have hc := mul_le_mul_of_nonneg_left hb (show 0 ≤ 8 * (4 * β) by positivity)
  unfold outgoingCost at *
  nlinarith only [h, hc]

private lemma log_reference_difference (n j k : ℕ) (s b t : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n))
    (y : RootConfig n) (u w : D → SU2) :
    let R := referenceRegionalWeight n j k s b t V T D y
    let U := rootedSection n V (Function.updateFinset y D u)
    let W := rootedSection n V (Function.updateFinset y D w)
    Real.log (R u) - Real.log (R w) =
      -(b * (integerEnergy j univ U - t * integerEnergy k T U) -
        b * (integerEnergy j univ W - t * integerEnergy k T W)) -
      (outgoingCost n s V D U - outgoingCost n s V D W) := by
  intro R U W
  have hmean (l : Link 4 n) (hl : l ∉ outgoingRows n D) : mean U l = mean W l := by
    apply SU2WilsonAveragedRegional.mean_rootedSection_depends
    intro i hi
    have hni : i ∉ D := fun hdi ↦ hl (mem_filter.mpr ⟨mem_univ _, i, hdi, hi⟩)
    simp [Function.updateFinset, hni]
  let term (X : Field (doubleIndex n)) (l : Link 4 n) :=
    relativeKernelCost s (mean X l) (V l)
  have hsum : outgoingCost n s V D U - outgoingCost n s V D W =
      (∑ l, term U l) - ∑ l, term W l := by
    change (∑ l ∈ outgoingRows n D, term U l) - (∑ l ∈ outgoingRows n D, term W l) = _
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_subset (subset_univ _) (fun l _ hl ↦ by simp [term, hmean l hl])
  change _ = (∑ l, relativeKernelCost s (mean U l) (V l)) -
    ∑ l, relativeKernelCost s (mean W l) (V l) at hsum
  rw [sum_relativeKernelCost_eq_log_density, sum_relativeKernelCost_eq_log_density] at hsum
  have hlog (v : D → SU2) :
      let X := rootedSection n V (Function.updateFinset y D v)
      Real.log (R v) = t * b * integerEnergy k T X - b * integerEnergy j univ X +
        Real.log (SU2WilsonAveragedBlock.density n s (V, X)) := by
    intro X
    change Real.log (Real.exp _ * (Real.exp _ * SU2WilsonAveragedBlock.density n s (V, X))) = _
    rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos (Real.exp_pos _)
      (SU2WilsonAveragedBlock.density_pos n s _)).ne',
      Real.log_mul (Real.exp_pos _).ne' (SU2WilsonAveragedBlock.density_pos n s _).ne',
      Real.log_exp, Real.log_exp]
    ring
  rw [hlog, hlog]
  change t * b * integerEnergy k T U - b * integerEnergy j univ U + _ -
    (t * b * integerEnergy k T W - b * integerEnergy j univ W + _) = _
  linarith only [hsum]

/-- An increment bound for the sourced kinetic action yields an upper bound
for the full Haar reference integral, with a positive fraction `ξ` of the
trial's outgoing cost saved when `0 < ξ`. The displacement integral uses
product Haar normalization exactly. -/
theorem reference_fiber_le (n j k : ℕ) {β b t a ξ E : ℝ}
    (hβ : 0 ≤ β) (hξ : 0 ≤ ξ) (hξ₄ : 4 * ξ ≤ 1) (ha : 16 * ξ ≤ a / 2)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n))
    (y : RootConfig n) (w : D → SU2) :
    let U (u : D → SU2) := rootedSection n V (Function.updateFinset y D u)
    let W := U w
    let R := referenceRegionalWeight n j k (4 * β) b t V T D y
    (∀ l ∈ outgoingRows n D, (1 / 2 : ℝ) ≤ ‖mean W l‖) →
    (∀ u, a * β * distanceCost u w - E ≤
      b * (integerEnergy j univ (U u) - t * integerEnergy k T (U u)) -
        b * (integerEnergy j univ W - t * integerEnergy k T W)) →
    (∫ u : D → SU2, R u) / R w ≤
      Real.exp ((1 - ξ) * outgoingCost n (4 * β) V D W + E +
        16 * ξ * ∑ l ∈ outgoingRows n D, (1 - ‖mean W l‖)) *
        SU2WilsonBlockIntegration.Thermal.laplace (a / 2 * β) ^ D.card := by
  intro U W R hw hkin
  let A := (1 - ξ) * outgoingCost n (4 * β) V D W + E +
    16 * ξ * ∑ l ∈ outgoingRows n D, (1 - ‖mean W l‖)
  have hpos (u : D → SU2) : 0 < R u := referenceRegionalWeight_pos n j k (4 * β) b t V T D y u
  have hbound (u : D → SU2) : R u ≤ R w * Real.exp A *
      Real.exp (-(a / 2 * β) * distanceCost u w) := by
    have hc := outgoing_cost_compare n hβ V D (Function.updateFinset y D u)
      (Function.updateFinset y D w) hw
    dsimp only at hc
    rw [distanceCost_update] at hc
    change outgoingCost n (4 * β) V D W ≤ 4 * outgoingCost n (4 * β) V D (U u) +
      16 * β * distanceCost u w + 16 * ∑ l ∈ outgoingRows n D, (1 - ‖mean W l‖) at hc
    have hk₀ : 0 ≤ outgoingCost n (4 * β) V D (U u) := by
      apply sum_nonneg
      intro l _
      exact (mul_nonneg (show 0 ≤ 4 * β by positivity)
        (sub_nonneg.mpr (abs_le.mp (abs_pairing_le (V l) (mean (U u) l))).2)).trans
        (relativeKernelCost_ge (by positivity) (norm_mean_le _ l) (V l))
    have hd₀ := WilsonGeneratedPeak.distanceCost_nonneg u w
    have hs := mul_le_mul_of_nonneg_right ha (mul_nonneg hβ hd₀)
    have ht := mul_le_mul_of_nonneg_right hξ₄ hk₀
    have hc' := mul_le_mul_of_nonneg_left hc hξ
    have hl := log_reference_difference n j k (4 * β) b t V T D y u w
    change Real.log (R u) - Real.log (R w) =
      -(b * (integerEnergy j univ (U u) - t * integerEnergy k T (U u)) -
        b * (integerEnergy j univ W - t * integerEnergy k T W)) -
      (outgoingCost n (4 * β) V D (U u) - outgoingCost n (4 * β) V D W) at hl
    have he : Real.log (R u) ≤ Real.log (R w) + A + (-(a / 2 * β) * distanceCost u w) := by
      dsimp only [A]
      linarith only [hc', hs, ht, hl, hkin u]
    simpa only [Real.exp_add, Real.exp_log (hpos u), Real.exp_log (hpos w)] using Real.exp_le_exp.mpr he
  have hi := integral_mono
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume R.continuous)
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume (show Continuous
      (fun u : D → SU2 ↦ R w * Real.exp A * Real.exp (-(a / 2 * β) * distanceCost u w)) by
      unfold distanceCost
      fun_prop)) hbound
  rw [integral_const_mul, integral_exp_distanceCost, Fintype.card_coe] at hi
  apply (div_le_iff₀ (hpos w)).mpr
  exact hi.trans_eq (by change R w * Real.exp A * _ = Real.exp A * _ * R w; ring)

/-- Only the physical plaquettes in the outgoing neighborhoods are needed
to put the trial centers in the annulus and pay their radial corrections. -/
theorem outgoing_radial_defect_le (n : ℕ) (D : Finset (RootIndex n))
    (W : Field (doubleIndex n)) {ε : ℝ}
    (hW : ∀ p ∈ WilsonKernelSourcedCore.outgoingPlaquettes n D,
      ‖quaternion (holonomy (fun i ↦ W (linkAt p i))) - 1‖ ≤ ε) :
    ∀ l ∈ outgoingRows n D, 1 - ‖mean W l‖ ≤ 32768 * ε ^ 2 := by
  intro l hl
  let N := SU2WilsonAveragedFiniteEnergy.meanCurvatureNeighborhood l
  have hsubset : N ⊆ WilsonKernelSourcedCore.outgoingPlaquettes n D := by
    intro p hp
    exact mem_biUnion.mpr ⟨l, hl, hp⟩
  have hterm (p : Plaquette 4 (doubleIndex n)) (hp : p ∈ N) :
      potential (holonomy (fun i ↦ W (linkAt p i))) ≤ ε ^ 2 / 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (hW p (hsubset hp)) 2
    rw [norm_quaternion_sub_one_sq] at h
    linarith only [h]
  have hcount : (N.card : ℝ) ≤ 256 := by
    exact_mod_cast SU2WilsonAveragedFiniteEnergy.card_meanCurvatureNeighborhood_le l
  have hN : (∑ p ∈ N, potential (holonomy (fun i ↦ W (linkAt p i)))) ≤ 128 * ε ^ 2 := by
    calc
      _ ≤ ∑ _p ∈ N, ε ^ 2 / 2 := sum_le_sum hterm
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        nlinarith only [mul_le_mul_of_nonneg_right hcount (show 0 ≤ ε ^ 2 / 2 by positivity)]
  have hm := SU2WilsonAveragedFiniteEnergy.meanDefect_local_curvature_le W l
  change meanDefect W l ≤ 256 * (∑ p ∈ N, _) at hm
  linarith only [hm, hN, norm_defect_le_meanDefect W l]

/-- The annular and summed radial estimates, with constants before the
geometry or trial are chosen. A zero chord bound gives zero debit. -/
theorem outgoing_trial_radial (n : ℕ) (D : Finset (RootIndex n))
    (W : Field (doubleIndex n)) {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1 / 256)
    (hW : ∀ p ∈ WilsonKernelSourcedCore.outgoingPlaquettes n D,
      ‖quaternion (holonomy (fun i ↦ W (linkAt p i))) - 1‖ ≤ ε) :
    (∀ l ∈ outgoingRows n D, (1 / 2 : ℝ) ≤ ‖mean W l‖) ∧
      16 * (∑ l ∈ outgoingRows n D, (1 - ‖mean W l‖)) ≤
        1048576 * ε ^ 2 * D.card := by
  have h := outgoing_radial_defect_le n D W hW
  constructor
  · intro l hl
    have hs := pow_le_pow_left₀ hε hε₁ 2
    linarith only [h l hl, hs]
  · have hs := sum_le_sum h
    rw [sum_const, nsmul_eq_mul] at hs
    have hc : ((outgoingRows n D).card : ℝ) ≤ 2 * D.card := by
      exact_mod_cast WilsonKernelSourcedCore.outgoingRows_card n D
    nlinarith only [hs, mul_le_mul_of_nonneg_right hc (show 0 ≤ 32768 * ε ^ 2 by positivity)]

open WilsonMaxwellBlock (parity parity_add_step_of_ne)

/-- The seed face at the even corner of a rooted cell. -/
def evenFace {n : ℕ} (p : Plaquette 4 n) : Plaquette 4 (doubleIndex n) :=
  (doubleSite p.1, p.2)

private lemma parity_even_step {n : ℕ} (x : Site 4 n) (ν : Fin 4) :
    parity (doubleSite x + step ν) ν = 1 := by
  apply Fin.ext
  change ((doubleSite x + step ν : Site 4 (doubleIndex n)) ν).val % 2 = 1
  have h := val_blockEdge_direction (n := n) (x, ν) (1 : Fin 2)
  rw [blockEdge_one] at h
  change ((doubleSite x + step ν : Site 4 (doubleIndex n)) ν).val = 2 * (x ν).val + 1 at h
  rw [h]
  omega

private lemma even_step_tree {n : ℕ} (x : Site 4 n) (μ ν : Fin 4) (h : μ < ν) :
    IsTree (doubleSite x + step μ, ν) := by
  refine ⟨?_, fun κ hκ ↦ ?_⟩
  · simp [parity_add_step_of_ne _ _ _ (ne_of_gt h)]
  · simp [parity_add_step_of_ne _ _ _ (ne_of_gt (h.trans hκ))]

/-- A seed face has one free root, in its inversely oriented slot 2. -/
def evenRoot {n : ℕ} (p : Plaquette 4 n) : RootIndex n := by
  let e := linkAt (evenFace p) 2
  have hpar : parity e.1 p.2.1.2 = 1 := parity_even_step p.1 p.2.1.2
  refine Sum.inr ⟨⟨e, ?_⟩, ?_⟩
  · intro he
    have h := (mem_range_blockPair_iff_transverse_even e).mp he _ (ne_of_gt p.2.2)
    change (parity e.1 p.2.1.2).val = 0 at h
    rw [hpar] at h
    exact (by decide : (1 : ℕ) ≠ 0) h
  · intro he
    have h := he.2 p.2.1.2 p.2.2
    exact (by decide : (1 : Fin 2) ≠ 0) (hpar.symm.trans h)

@[simp] private lemma rootLink_evenRoot {n : ℕ} (p : Plaquette 4 n) :
    SU2WilsonAveragedRegional.rootLink n (evenRoot p) = linkAt (evenFace p) 2 := rfl

private lemma evenRoot_injective {n : ℕ} : Function.Injective (evenRoot (n := n)) := by
  intro p q h
  have he := congrArg (SU2WilsonAveragedRegional.rootLink n) h
  simp only [rootLink_evenRoot] at he
  have hd : p.2.1.1 = q.2.1.1 := congrArg Prod.snd he
  have hx : doubleSite p.1 + step p.2.1.2 = doubleSite q.1 + step q.2.1.2 := congrArg Prod.fst he
  have hν : p.2.1.2 = q.2.1.2 := by
    by_contra hn
    have hv := congrArg (fun x ↦ parity x p.2.1.2) hx
    rw [parity_even_step, parity_add_step_of_ne _ _ _ hn, parity_doubleSite] at hv
    exact (by decide : (1 : Fin 2) ≠ 0) hv
  rw [hν] at hx
  exact Prod.ext (doubleSite_injective (add_right_cancel hx)) (Subtype.ext (Prod.ext hd hν))

/-- The even seed coordinate set belonging to a selection of faces. -/
def evenRoots {n : ℕ} (S : Finset (Plaquette 4 n)) : Finset (RootIndex n) :=
  S.map ⟨evenRoot, evenRoot_injective⟩

private lemma even_face_holonomy {n : ℕ} (p : Plaquette 4 n) (V : Field n) (u : RootConfig n) :
    holonomy (fun i ↦ rootedSection n V u (linkAt (evenFace p) i)) =
      (rootedSection n V u (SU2WilsonAveragedRegional.rootLink n (evenRoot p)))⁻¹ := by
  let U := rootedSection n V u
  have htree (l : Link 4 (doubleIndex n)) (hl : IsTree l) : U l = 1 := by
    have hg : gaugeFix U = U := SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField n _ _
    rw [← congrFun hg l]
    exact gaugeFix_tree _ _ hl
  have h0 : IsTree (linkAt (evenFace p) 0) := by
    change IsTree (doubleSite p.1, p.2.1.1)
    simp [IsTree]
  have h1 : IsTree (linkAt (evenFace p) 1) := even_step_tree _ _ _ p.2.2
  have h3 : IsTree (linkAt (evenFace p) 3) := by
    change IsTree (doubleSite p.1, p.2.1.2)
    simp [IsTree]
  change holonomy (fun i ↦ U (linkAt (evenFace p) i)) = _
  simp only [holonomy, htree _ h0, htree _ h1, htree _ h3, rootLink_evenRoot,
    one_mul, inv_one, mul_one]
  rfl

private lemma rooted_rel_evenRoot {n : ℕ} (p : Plaquette 4 n) (V : Field n)
    (u w : RootConfig n) :
    let e := SU2WilsonAveragedRegional.rootLink n (evenRoot p)
    rootedSection n V u e * (rootedSection n V w e)⁻¹ = u (evenRoot p) * (w (evenRoot p))⁻¹ := by
  open SU2WilsonAveragedHaarFrames in
  intro e
  have h (v : RootConfig n) : extendNoise n v e = v (evenRoot p) := by
    have hv (i : RootIndex n) : extendNoise n v (SU2WilsonAveragedRegional.rootLink n i) = v i := by
      cases i with
      | inl i => exact extendNoise_index n v (.inl (.inr i))
      | inr i =>
        change extendNoise n v (blockIndexEquiv 4 n (.inr i.val)) = v (.inr i)
        simp only [extendNoise_index, dite_eq_right i.property]
    exact hv _
  rw [rootedSection_eq_extendNoise, rootedSection_eq_extendNoise]
  simp only [Pi.mul_apply, h]
  group

/-- The even seed faces detect the whole rooted displacement on every
submask. This is a full-group estimate around an arbitrary trial field. -/
theorem even_root_chord_budget {n : ℕ} (S : Finset (Plaquette 4 n))
    (V : Field n) (y : RootConfig n) (u w : evenRoots S → SU2) :
    let U := rootedSection n V (Function.updateFinset y (evenRoots S) u)
    let W := rootedSection n V (Function.updateFinset y (evenRoots S) w)
    2 * distanceCost u w ≤ ∑ p : Plaquette 4 (doubleIndex n),
      ‖quaternion (holonomy (fun i ↦ U (linkAt p i))) -
        quaternion (holonomy (fun i ↦ W (linkAt p i)))‖ ^ 2 := by
  intro U W
  let v := Function.updateFinset y (evenRoots S) u
  let z := Function.updateFinset y (evenRoots S) w
  let f (p : Plaquette 4 (doubleIndex n)) :=
    ‖quaternion (holonomy (fun i ↦ U (linkAt p i))) -
      quaternion (holonomy (fun i ↦ W (linkAt p i)))‖ ^ 2
  have hface : Function.Injective (evenFace (n := n)) := by
    intro p q h
    have hplane : (evenFace p).2 = (evenFace q).2 := congrArg Prod.snd h
    exact Prod.ext (doubleSite_injective (congrArg Prod.fst h)) hplane
  let g : Plaquette 4 n ↪ Plaquette 4 (doubleIndex n) := ⟨evenFace, hface⟩
  have hv (p : Plaquette 4 n) : f (g p) = 2 * potential (v (evenRoot p) * (z (evenRoot p))⁻¹) := by
    change ‖quaternion (holonomy (fun i ↦ rootedSection n V v (linkAt (evenFace p) i))) -
      quaternion (holonomy (fun i ↦ rootedSection n V z (linkAt (evenFace p) i)))‖ ^ 2 = _
    rw [even_face_holonomy, even_face_holonomy]
    simp only [SU2WilsonAveragedLinearization.quaternion_inv_star, ← star_sub, norm_star,
      ← WilsonActionTaylor.norm_relative_chord, rooted_rel_evenRoot, norm_quaternion_sub_one_sq]
  have hD : distanceCost v z = ∑ i ∈ evenRoots S, potential (v i * (z i)⁻¹) := by
    unfold distanceCost
    apply (sum_subset (subset_univ _) (fun i _ hi ↦ ?_)).symm
    simp [v, z, Function.updateFinset, hi, SU2WilsonAssembly.Periodic.potential_one]
  change 2 * distanceCost u w ≤ ∑ p, f p
  calc
    _ = 2 * distanceCost v z := by rw [distanceCost_update]
    _ = ∑ p ∈ S, f (g p) := by
      rw [hD, evenRoots, sum_map, mul_sum]
      exact sum_congr rfl (fun p _ ↦ (hv p).symm)
    _ = ∑ p ∈ S.map g, f p := (sum_map S g f).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _ ↦ sq_nonneg _)

open WilsonKineticReference (wilsonReserve wilsonReserve_pos)
open WilsonKineticWinding (integerEnergyUpper integerEnergy_nonneg integerEnergy_mono
  integerEnergy_lower integerEnergy_upper integerEnergyUpper_pos)

/-- A flat physical field has zero complete winding energy on each face selection. -/
theorem integer_energy_eq_zero_of_flat {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n))
    (W : Field n) (hW : ∀ p : Plaquette 4 n, holonomy (fun i ↦ W (linkAt p i)) = 1) :
    integerEnergy j T W = 0 := by
  have hflat : SU2WilsonAssembly.ScaleTwo.totalAction n W = 0 := by
    simp [SU2WilsonAssembly.ScaleTwo.totalAction_apply, hW, SU2WilsonAssembly.Periodic.potential_one]
  have h := integerEnergy_upper j W
  rw [hflat, mul_zero] at h
  exact le_antisymm ((integerEnergy_mono j (subset_univ T) W).trans h) (integerEnergy_nonneg j T W)

/-- The frozen source coefficient pays the full quadratic displacement
bound for the completed winding energy. -/
theorem sourceRate_integerEnergyUpper_le :
    96 * (WilsonKineticResponse.sourceRate * integerEnergyUpper) ≤ wilsonReserve / 8 := by
  have h := mul_le_mul_of_nonneg_left WilsonKineticWindingSources.integerEnergyUpper_le
    WilsonKineticResponse.sourceRate_pos.le
  have hδ : 6 * SU2WilsonAveragedStability.localHistoryRadius ≤ wilsonReserve / 8 := by
    norm_num [SU2WilsonAveragedStability.localHistoryRadius, wilsonReserve]
  linarith only [h, hδ, WilsonKineticResponse.sourceRate_mul_upper,
    WilsonKineticWindingSources.localHistoryCoercivity_four_le_radius]

/-- For a physical flat trial, the kinetic increment is paid on every
even seed submask, with the complete source and the frozen source rate.
Flatness is required only at the trial and allows arbitrary windings. -/
theorem even_root_flat_kinetic (n j k : ℕ) {β b t : ℝ} (hβ : 0 ≤ β) (hb : β / 2 ≤ b)
    (ht : 0 ≤ t) (ht₁ : t ≤ WilsonKineticResponse.sourceRate) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (Plaquette 4 n))
    (y : RootConfig n) (w : evenRoots S → SU2) :
    let U (u : evenRoots S → SU2) := rootedSection n V (Function.updateFinset y (evenRoots S) u)
    let W := U w
    (∀ p : Plaquette 4 (doubleIndex n), holonomy (fun i ↦ W (linkAt p i)) = 1) →
    ∀ u, (wilsonReserve / 4) * β * distanceCost u w ≤
      b * (integerEnergy j univ (U u) - t * integerEnergy k T (U u)) -
        b * (integerEnergy j univ W - t * integerEnergy k T W) := by
  intro U W hflat u
  let P := SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)
  have hmass : distanceCost u w ≤ P (U u) := by
    have h := even_root_chord_budget S V y u w
    change 2 * distanceCost u w ≤ ∑ p : Plaquette 4 (doubleIndex n),
      ‖quaternion (holonomy (fun i ↦ U u (linkAt p i))) -
        quaternion (holonomy (fun i ↦ W (linkAt p i)))‖ ^ 2 at h
    simp only [hflat, quaternion_one, norm_quaternion_sub_one_sq, ← mul_sum] at h
    unfold P
    rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply]
    linarith only [h]
  have hσ₀ : WilsonKineticResponse.sourceRate * integerEnergyUpper ≤ wilsonReserve / 2 := by
    linarith only [sourceRate_integerEnergyUpper_le, wilsonReserve_pos]
  have hσ := (mul_le_mul_of_nonneg_right ht₁ integerEnergyUpper_pos.le).trans hσ₀
  have hsrc := (integerEnergy_mono k (subset_univ T) (U u)).trans (integerEnergy_upper k (U u))
  have hA := SU2WilsonAssembly.ScaleTwo.totalAction_nonneg (doubleIndex n) (U u)
  have hsp := mul_le_mul_of_nonneg_left hsrc ht
  have hbase := integerEnergy_lower j (U u)
  have hkin : (wilsonReserve / 2) * distanceCost u w ≤
      integerEnergy j univ (U u) - t * integerEnergy k T (U u) := by
    have hh := mul_le_mul_of_nonneg_right hσ hA
    have hm := mul_le_mul_of_nonneg_left hmass (show 0 ≤ wilsonReserve / 2 by positivity [wilsonReserve_pos])
    dsimp only [P] at hm
    linarith only [hsp, hh, hbase, hm]
  rw [integer_energy_eq_zero_of_flat j univ W hflat, integer_energy_eq_zero_of_flat k T W hflat]
  have hbb := mul_le_mul_of_nonneg_right hb
    (mul_nonneg (by positivity [wilsonReserve_pos] : 0 ≤ wilsonReserve / 2)
      (WilsonGeneratedPeak.distanceCost_nonneg u w))
  nlinarith only [hbb, mul_le_mul_of_nonneg_left hkin (by linarith only [hβ, hb] : 0 ≤ b)]

/-- At flat physical trials, the full sourced reference on the even seed
fibers saves the fixed fraction `wilsonReserve / 128` of the actual
outgoing debit. The estimate also allows flat trials misaligned with the
held field `V`. -/
theorem even_root_flat_reference_fiber_le (n j k : ℕ) {β b t : ℝ}
    (hβ : 0 ≤ β) (hb : β / 2 ≤ b) (ht : 0 ≤ t) (ht₁ : t ≤ WilsonKineticResponse.sourceRate)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (Plaquette 4 n))
    (y : RootConfig n) (w : evenRoots S → SU2) :
    let D := evenRoots S
    let W := rootedSection n V (Function.updateFinset y D w)
    let R := referenceRegionalWeight n j k (4 * β) b t V T D y
    (∀ p : Plaquette 4 (doubleIndex n), holonomy (fun i ↦ W (linkAt p i)) = 1) →
    (∫ u : D → SU2, R u) / R w ≤
      Real.exp ((1 - wilsonReserve / 128) * outgoingCost n (4 * β) V D W) *
        SU2WilsonBlockIntegration.Thermal.laplace (wilsonReserve / 8 * β) ^ D.card := by
  intro D W R hflat
  have hr := outgoing_trial_radial n D W (ε := 0) le_rfl (by norm_num) (by
    intro p _
    rw [hflat p]
    simp)
  have hs : 16 * (∑ l ∈ outgoingRows n D, (1 - ‖mean W l‖)) ≤ 0 := by
    simpa using hr.2
  have hξ : 0 ≤ wilsonReserve / 128 := by positivity [wilsonReserve_pos]
  have h := reference_fiber_le n j k (β := β) (b := b) (t := t) (a := wilsonReserve / 4)
    (ξ := wilsonReserve / 128) (E := 0) hβ hξ (by norm_num [wilsonReserve]) (by ring_nf; rfl)
    V T D y w hr.1
  have hk := even_root_flat_kinetic n j k hβ hb ht ht₁ V T S y w hflat
  specialize h (fun u ↦ by simpa only [sub_zero] using hk u)
  rw [show wilsonReserve / 4 / 2 = wilsonReserve / 8 by ring] at h
  have hLap : 0 ≤ SU2WilsonBlockIntegration.Thermal.laplace (wilsonReserve / 8 * β) ^ D.card :=
    pow_nonneg (SU2WilsonBlockIntegration.Thermal.laplace_pos _).le _
  refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hLap)
  have he := mul_le_mul_of_nonneg_left hs hξ
  linarith only [he]

/-- On a flat physical trial, a gain in the outgoing pairing gives a
lower bound on the change in the reference log weight. The radial
normalizer and a nonnegative source can only increase that gain. -/
theorem flat_trial_log_reference_lower (n j k : ℕ) {s b t : ℝ}
    (hs : 0 ≤ s) (hb : 0 ≤ b) (ht : 0 ≤ t) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n))
    (y : RootConfig n) (u w : D → SU2) :
    let U := rootedSection n V (Function.updateFinset y D u)
    let W := rootedSection n V (Function.updateFinset y D w)
    let R := referenceRegionalWeight n j k s b t V T D y
    (∀ p : Plaquette 4 (doubleIndex n), holonomy (fun i ↦ W (linkAt p i)) = 1) →
    s * (∑ l ∈ outgoingRows n D, (pairing (V l) (mean U l) - pairing (V l) (mean W l))) -
      b * integerEnergyUpper * SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U ≤
      Real.log (R u) - Real.log (R w) := by
  intro U W R hflat
  have hl := log_reference_difference n j k s b t V T D y u w
  change Real.log (R u) - Real.log (R w) =
      -(b * (integerEnergy j univ U - t * integerEnergy k T U) -
        b * (integerEnergy j univ W - t * integerEnergy k T W)) -
      (outgoingCost n s V D U - outgoingCost n s V D W) at hl
  rw [integer_energy_eq_zero_of_flat j univ W hflat, integer_energy_eq_zero_of_flat k T W hflat] at hl
  have hr := outgoing_radial_defect_le n D W (ε := 0) (by intro p _; rw [hflat p]; simp)
  have hrow (l : Link 4 n) (hl : l ∈ outgoingRows n D) :
      s * (pairing (V l) (mean U l) - pairing (V l) (mean W l)) ≤
        relativeKernelCost s (mean W l) (V l) - relativeKernelCost s (mean U l) (V l) := by
    have h := hr l hl
    have hunit : ‖mean W l‖ = 1 := by linarith only [h, norm_mean_le W l]
    have hr0 : radialRemainder s 1 = 0 := by unfold radialRemainder; ring
    rw [relativeKernelCost_eq, hunit, hr0, add_zero]
    linarith only [WilsonRegionalNormalization.relativeCost_upper_linear hs (norm_mean_le U l) (V l)]
  have hrows := sum_le_sum hrow
  rw [← mul_sum] at hrows
  have hcost : s * (∑ l ∈ outgoingRows n D, (pairing (V l) (mean U l) - pairing (V l) (mean W l))) ≤
      outgoingCost n s V D W - outgoingCost n s V D U := by
    simpa only [sum_sub_distrib, outgoingCost] using hrows
  have henergy := mul_le_mul_of_nonneg_left (integerEnergy_upper j U) hb
  have hsource := mul_nonneg (mul_nonneg hb ht) (integerEnergy_nonneg k T U)
  linarith only [hl, hcost, henergy, hsource]

/-- The physical face displacements have exact incidence budgets of six
in the counting norm and twenty-four in the squared norm. -/
theorem plaquette_chord_budgets {n : ℕ} (U W : Field n) :
    let d (e : Link 4 n) := ‖quaternion (U e) - quaternion (W e)‖
    let c (p : Plaquette 4 n) := ‖quaternion (holonomy (fun i ↦ U (linkAt p i))) -
      quaternion (holonomy (fun i ↦ W (linkAt p i)))‖
    (∑ p, c p) ≤ 6 * ∑ e, d e ∧ (∑ p, c p ^ 2) ≤ 24 * ∑ e, d e ^ 2 := by
  intro d c
  have h (p : Plaquette 4 n) : c p ≤ ∑ i : Fin 4, d (linkAt p i) :=
    WilsonRegionalSourceErasure.holonomy_distance (fun i ↦ U (linkAt p i)) (fun i ↦ W (linkAt p i))
  constructor
  · exact (sum_le_sum fun p _ ↦ h p).trans_eq (SU2WilsonAveragedCurvature.sum_linkAt_total d)
  · have hs (p : Plaquette 4 n) : c p ^ 2 ≤ 4 * ∑ i : Fin 4, d (linkAt p i) ^ 2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (h p) 2).trans ?_
      simpa only [card_univ, Fintype.card_fin, Nat.cast_ofNat] using
        (sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 4))) (f := fun i ↦ d (linkAt p i)))
    calc
      _ ≤ ∑ p, 4 * ∑ i : Fin 4, d (linkAt p i) ^ 2 := sum_le_sum fun p _ ↦ hs p
      _ = _ := by
        rw [← mul_sum, SU2WilsonAveragedCurvature.sum_linkAt_total (fun e ↦ d e ^ 2)]
        ring

end Mettapedia.QuantumTheory.YangMills.WilsonErasureReference
