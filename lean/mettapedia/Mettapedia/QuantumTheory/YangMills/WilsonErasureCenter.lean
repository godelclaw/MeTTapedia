/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonErasureReference

/-!
# Centering the normalized outgoing Wilson kernel on even seed fibers

Every ordered pair in the rooted average reads at most one even seed
coordinate. The mean is affine in the ambient quaternion increments.
The normal-to-sphere term after subtraction of the group tangent is
controlled by the actual outgoing alignment at the trial. The sample
ranges over the full Haar coordinates, including zero outgoing means.
At a flat stationary trial this yields two product-Haar bounds for the
complete sourced reference partition.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical Quaternion InnerProductSpace
open Finset MeasureTheory

namespace Mettapedia.QuantumTheory.YangMills.WilsonErasureCenter

open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel
open SU2WilsonAveragedHessian (radialMean radialZ hasDerivAt_log_radialZ radialMean_le_one)
open SU2WilsonAveragedPaths SU2WilsonAveragedClassical SU2WilsonAveragedNormalizer
open SU2WilsonAveragedBlock (Field)
open SU2WilsonAveragedRooted SU2WilsonAveragedRegional
open WilsonErasureReference (evenRoot evenRoots mean_chord_budget)
open WilsonKernelConditionalCoercivity
open WilsonKernelSourcedCore (outgoingRows)
open WilsonGeneratedPeak (distanceCost distanceCost_update relative_kernel_annular_remainder integral_exp_distanceCost)
open SU2WilsonBlockIntegration (potential)
open WilsonActionTaylor (relativeScore relative_increment_error)
open MaxwellAveragedBlock (cellPoint Cell val_add_one_mod_two)

private lemma logZ_fderiv_radial (s : ℝ) {q : ℍ} (hq : 0 < ‖q‖) :
    fderiv ℝ (fun x ↦ Real.log (Z s x)) q =
      innerSL ℝ ((s * radialMean s ‖q‖) • (‖q‖⁻¹ • q)) := by
  have hnorm := (hasStrictFDerivAt_norm_sq q).hasFDerivAt.sqrt (pow_ne_zero 2 hq.ne')
  have he : (fun x : ℍ ↦ Real.sqrt (‖x‖ ^ 2)) = fun x ↦ ‖x‖ :=
    funext fun x ↦ Real.sqrt_sq (norm_nonneg x)
  have hd : (1 / (2 * Real.sqrt (‖q‖ ^ 2)) : ℝ) • (2 • innerSL ℝ q) =
      ‖q‖⁻¹ • innerSL ℝ q := by
    rw [Real.sqrt_sq (norm_nonneg q), two_smul, smul_add, ← add_smul]
    congr 1
    field_simp
    norm_num
  rw [he, hd] at hnorm
  have h := (hasDerivAt_log_radialZ s ‖q‖).comp_hasFDerivAt q hnorm
  have hf : ((fun r ↦ Real.log (radialZ s r)) ∘ (fun x : ℍ ↦ ‖x‖)) =
      fun x ↦ Real.log (Z s x) := by
    funext x
    change Real.log (radialZ s ‖x‖) = Real.log (Z s x)
    rw [Z_eq_radial]
    rfl
  rw [← hf, h.fderiv, smul_smul, smul_smul, map_smul]

/-- The derivative of the full normalized cost is small when the trial mean
direction aligns with the retained link. It includes the radial derivative. -/
theorem kernel_alignment_derivative {s : ℝ} (hs : 0 ≤ s) {q : ℍ} (hq : (1 / 2 : ℝ) ≤ ‖q‖)
    (v : SU2) :
    ‖fderiv ℝ (fun x : ℍ ↦ relativeKernelCost s x v) q‖ ≤
      s * ‖‖q‖⁻¹ • q - quaternion v‖ + 16 := by
  have hpos : 0 < ‖q‖ := by linarith only [hq]
  let b : ℍ := ‖q‖⁻¹ • q
  have hb : ‖b‖ = 1 := by
    simp [b, norm_smul, hpos.ne']
  have hr : 0 ≤ s * (1 - radialMean s ‖q‖) :=
    mul_nonneg hs (sub_nonneg.mpr (radialMean_le_one s ‖q‖))
  rw [WilsonKernelGlobalJets.relativeKernelCost_fderiv, logZ_fderiv_radial s hpos,
    ← map_smul, ← map_add, innerSL_apply_norm]
  change ‖(-s) • quaternion v + (s * radialMean s ‖q‖) • b‖ ≤ s * ‖b - quaternion v‖ + 16
  have hx : (-s) • quaternion v + (s * radialMean s ‖q‖) • b =
      s • (b - quaternion v) - (s * (1 - radialMean s ‖q‖)) • b := by
    simp only [smul_sub, neg_smul, mul_sub, mul_one, sub_smul]
    abel
  rw [hx]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs,
    abs_of_nonneg hr, hb, mul_one]
  exact add_le_add_right (radial_coefficient_le_sixteen hs hq) _

private lemma evenRoot_own_parity {n : ℕ} (p : Plaquette 4 n) :
    let e := rootLink n (evenRoot p)
    (e.1 e.2).val % 2 = 0 := by
  change ((doubleSite p.1 + step p.2.val.2 : Site 4 (doubleIndex n)) p.2.val.1).val % 2 = 0
  simp only [Pi.add_apply, step, ite_eq_right (ne_of_lt p.2.prop), add_zero, doubleSite,
    val_doubleCoordinate]
  omega

private lemma evenRoot_mem_own_parity {n : ℕ} (S : Finset (Plaquette 4 n))
    {i : RootIndex n} (hi : i ∈ evenRoots S) :
    let e := rootLink n i
    (e.1 e.2).val % 2 = 0 := by
  obtain ⟨p, _, hp⟩ := mem_map.mp hi
  change evenRoot p = i at hp
  rw [← hp]
  exact evenRoot_own_parity p

/-- The two-link words in the actual mean cannot read two varied links
of an even seed fiber. Their quadratic increment vanishes identically. -/
theorem even_root_pairQuadratic_zero (n : ℕ) (V : Field n) (S : Finset (Plaquette 4 n))
    (u w : RootConfig n) (hag : ∀ i ∉ evenRoots S, u i = w i) (l : Link 4 n) :
    let U := rootedSection n V u
    let W := rootedSection n V w
    pairQuadratic n (fun e ↦ quaternion (U e) - quaternion (W e)) l = 0 := by
  intro U W
  have hsame (e : Link 4 (doubleIndex n)) (he : (e.1 e.2).val % 2 ≠ 0) : U e = W e := by
    apply rootedSection_depends
    intro i hi
    apply hag i
    intro hS
    apply he
    simpa only [(mem_rootSupport n e i).mp hi] using evenRoot_mem_own_parity S hS
  unfold pairQuadratic pairMean
  have hzero (ε : Cell 4) :
      let z := cellPoint l.1 ε
      let e₀ : Link 4 (doubleIndex n) := (z, l.2)
      let e₁ : Link 4 (doubleIndex n) := (z + step l.2, l.2)
      (quaternion (U e₀) - quaternion (W e₀)) *
        (quaternion (U e₁) - quaternion (W e₁)) = 0 := by
    intro z e₀ e₁
    by_cases h : (z l.2).val % 2 = 0
    · have hodd : (e₁.1 e₁.2).val % 2 ≠ 0 := by
        change ((z + step l.2 : Site 4 (doubleIndex n)) l.2).val % 2 ≠ 0
        simp only [Pi.add_apply, step, ite_true, val_add_one_mod_two]
        omega
      rw [hsame e₁ hodd, sub_self, mul_zero]
    · rw [hsame e₀ h, sub_self, zero_mul]
  simp only [hzero, sum_const_zero, smul_zero]

private lemma rooted_field_agree_on_untouched_row (n : ℕ) (V : Field n) (D : Finset (RootIndex n))
    (u w : RootConfig n) (hag : ∀ i ∉ D, u i = w i) {l : Link 4 n}
    (hl : l ∉ outgoingRows n D) {e : Link 4 (doubleIndex n)} (he : e ∈ meanEdges n l) :
    rootedSection n V u e = rootedSection n V w e := by
  apply rootedSection_depends
  intro i hi
  apply hag i
  intro hdi
  exact hl (mem_filter.mpr ⟨mem_univ _, i, hdi, mem_biUnion.mpr ⟨e, he, hi⟩⟩)

/-- The centered outgoing cost loses at most `(s * a + 16) / 8` times
the rooted displacement when the touched trial directions have alignment
chord at most `a`. The upper envelope uses a width-linear remainder on
the full unit ball of sample centers. -/
theorem even_root_outgoing_centered_bounds (n : ℕ) {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a)
    (V : Field n) (S : Finset (Plaquette 4 n)) (u w : RootConfig n)
    (hag : ∀ i ∉ evenRoots S, u i = w i) :
    let D := evenRoots S
    let U := rootedSection n V u
    let W := rootedSection n V w
    (∀ l ∈ outgoingRows n D, (3 / 4 : ℝ) ≤ ‖mean W l‖) →
    (∀ l ∈ outgoingRows n D, ‖‖mean W l‖⁻¹ • mean W l - quaternion (V l)‖ ≤ a) →
    let Δ := nextCost n s V (fun e ↦ quaternion (U e)) - nextCost n s V (fun e ↦ quaternion (W e)) -
      response n s V W (fun e ↦ relativeScore (U e) (W e) * quaternion (W e));
    -((s * a + 16) / 8) * distanceCost u w ≤ Δ ∧
      Δ ≤ ((2 : ℝ)^59 * (s + 1) + (s * a + 16) / 8) * distanceCost u w := by
  intro D U W hann halign
  let H (e : Link 4 (doubleIndex n)) := relativeScore (U e) (W e) * quaternion (W e)
  let N (e : Link 4 (doubleIndex n)) := -(potential (U e * (W e)⁻¹)) • quaternion (W e)
  have hinc : (fun e ↦ quaternion (U e) - quaternion (W e)) = H + N := by
    funext e
    exact (sub_eq_iff_eq_add.mp (relative_increment_error (U e) (W e))).trans (add_comm _ _)
  have hmean (l : Link 4 n) :
      pairMean n (fun e ↦ quaternion (U e)) l - pairMean n (fun e ↦ quaternion (W e)) l =
        pairLinear n W H l + pairLinear n W N l := by
    rw [pairMean_expansion, even_root_pairQuadratic_zero n V S u w hag, add_zero, hinc, pairLinear_add]
  have hU (l : Link 4 n) : mean U l = pairMean n (fun e ↦ quaternion (U e)) l := pairMean_rooted n V u l
  have hW (l : Link 4 n) : mean W l = pairMean n (fun e ↦ quaternion (W e)) l := pairMean_rooted n V w l
  let L (l : Link 4 n) := fderiv ℝ (fun q : ℍ ↦ relativeKernelCost s q (V l))
    (pairMean n (fun e ↦ quaternion (W e)) l)
  have hL (l : Link 4 n) : L l = fderiv ℝ (fun q : ℍ ↦ relativeKernelCost s q (V l)) (mean W l) := by
    dsimp only [L]
    rw [hW]
  have hdelta (l : Link 4 n) : mean U l - mean W l = pairLinear n W H l + pairLinear n W N l := by
    rw [hU, hW]
    exact hmean l
  have hcost (l : Link 4 n) : relativeKernelCost s (mean W l) (V l) +
      L l (pairLinear n W H l) + L l (pairLinear n W N l) ≤ relativeKernelCost s (mean U l) (V l) := by
    have hdiff := kernelCost_supporting s (mean W l) (mean U l) (V l)
    rw [hdelta, map_add, ← hL] at hdiff
    simpa only [add_assoc] using hdiff
  have hbound (l : Link 4 n) : |L l (pairLinear n W N l)| ≤ (s * a + 16) * ‖pairLinear n W N l‖ := by
    by_cases hl : l ∈ outgoingRows n D
    · rw [← Real.norm_eq_abs, hL]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        ((kernel_alignment_derivative hs (le_trans (by norm_num) (hann l hl)) (V l)).trans
          (add_le_add_left (mul_le_mul_of_nonneg_left (halign l hl) hs) _)) (norm_nonneg _))
    · have hn (e : Link 4 (doubleIndex n)) (he : e ∈ meanEdges n l) : N e = 0 := by
        change -(potential (U e * (W e)⁻¹)) • quaternion (W e) = 0
        have heq : U e = W e := rooted_field_agree_on_untouched_row n V D u w hag hl he
        rw [heq, mul_inv_cancel,
          SU2WilsonAssembly.Periodic.potential_one, neg_zero, zero_smul]
      have hp : pairLinear n W N l = 0 := by
        unfold pairLinear
        have ht (ε : Cell 4) : (N (cellPoint l.1 ε, l.2) * quaternion (W (cellPoint l.1 ε + step l.2, l.2)) +
            quaternion (W (cellPoint l.1 ε, l.2)) * N (cellPoint l.1 ε + step l.2, l.2)) = 0 := by
          rw [hn _ (mem_biUnion.mpr ⟨ε, mem_univ _, by simp⟩),
            hn _ (mem_biUnion.mpr ⟨ε, mem_univ _, by simp⟩), zero_mul, mul_zero, add_zero]
        simp only [ht, sum_const_zero, smul_zero]
      simp [hp]
  have hN : |response n s V W N| ≤ ((s * a + 16) / 8) * distanceCost u w := by
    change |∑ l, L l (pairLinear n W N l)| ≤ _
    calc
      _ ≤ ∑ l, (s * a + 16) * ‖pairLinear n W N l‖ :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ ↦ hbound l)
      _ = (s * a + 16) * ∑ l, ‖pairLinear n W N l‖ := by rw [mul_sum]
      _ ≤ _ := by
        have h := pairLinear_sum n W N
        change (∑ l, ‖pairLinear n W N l‖) ≤ (1 / 8 : ℝ) * ∑ e, ‖N e‖ at h
        dsimp only [N] at h
        rw [rooted_radial_sum n V u w] at h
        exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by unfold distanceCost; ring)
  have hsum := sum_le_sum (s := (univ : Finset (Link 4 n))) (fun l _ ↦ hcost l)
  simp only [sum_add_distrib] at hsum
  have hsums : nextCost n s V (fun e ↦ quaternion (W e)) + response n s V W H +
      response n s V W N ≤ nextCost n s V (fun e ↦ quaternion (U e)) := by
    unfold nextCost response
    simpa only [hU, hW, L] using hsum
  constructor
  · linarith only [hsums, (abs_le.mp hN).1]
  · let J : ℝ := (2 : ℝ)^60 * (s + 1)
    have hrow (l : Link 4 n) : relativeKernelCost s (mean U l) (V l) - relativeKernelCost s (mean W l) (V l) -
        L l (pairLinear n W H l) - L l (pairLinear n W N l) ≤ J * ‖mean U l - mean W l‖ ^ 2 := by
      by_cases hl : l ∈ outgoingRows n D
      · have hr := (abs_le.mp (relative_kernel_annular_remainder hs (mean U l) (mean W l) (hann l hl)
          (norm_mean_le W l) (norm_mean_le U l) (V l))).2
        have hd : (fderiv ℝ (fun q : ℍ ↦ relativeKernelCost s q (V l)) (mean W l)) (mean U l - mean W l) =
            L l (pairLinear n W H l) + L l (pairLinear n W N l) := by
          rw [hdelta, map_add, ← hL]
        rw [hd] at hr
        linarith only [hr]
      · have hm : mean U l = mean W l := SU2WilsonAveragedRegional.mean_rootedSection_depends n V l u w (by
          intro i hi
          exact hag i (fun hdi ↦ hl (mem_filter.mpr ⟨mem_univ _, i, hdi, hi⟩)))
        have hd := congrArg (L l) (hdelta l)
        rw [hm, sub_self, map_zero, map_add] at hd
        simp only [hm, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
        linarith only [hd]
    have hrowSum := sum_le_sum (s := (univ : Finset (Link 4 n))) (fun l _ ↦ hrow l)
    simp only [sum_sub_distrib, ← mul_sum] at hrowSum
    have hc : (∑ l : Link 4 n, ‖mean U l - mean W l‖ ^ 2) ≤ (1 / 2 : ℝ) * distanceCost u w :=
      mean_chord_budget n V u w
    have htotal : nextCost n s V (fun e ↦ quaternion (U e)) - nextCost n s V (fun e ↦ quaternion (W e)) -
        response n s V W H - response n s V W N ≤ J * ((1 / 2 : ℝ) * distanceCost u w) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity [J]))
      have eu : nextCost n s V (fun e ↦ quaternion (U e)) =
          ∑ l, relativeKernelCost s (mean U l) (V l) := by simp only [nextCost, hU]
      have ew : nextCost n s V (fun e ↦ quaternion (W e)) =
          ∑ l, relativeKernelCost s (mean W l) (V l) := by simp only [nextCost, hW]
      rw [eu, ew]
      exact hrowSum
    dsimp only [J] at htotal
    have hp : (2 : ℝ)^60 * (s+1) * ((1/2 : ℝ) * distanceCost u w) =
        (2 : ℝ)^59 * (s+1) * distanceCost u w := by ring
    rw [hp] at htotal
    linarith only [htotal, (abs_le.mp hN).2]

open WilsonKineticReference (wilsonReserve wilsonReserve_pos)
open WilsonKineticWinding (integerEnergy integerEnergyUpper integerEnergyUpper_pos integerEnergy_nonneg integerEnergy_upper)
open WilsonMatchedCollar (referenceRegionalWeight referenceRegionalWeight_pos)
open WilsonErasureReference (integer_energy_eq_zero_of_flat plaquette_chord_budgets even_root_flat_kinetic)

private lemma log_reference_centered_eq (n j k : ℕ) (s b t : ℝ) (V : Field n)
    (D : Finset (RootIndex n)) (T : Finset (Plaquette 4 (doubleIndex n))) (y : RootConfig n)
    (u w : D → SU2) :
    let U := rootedSection n V (Function.updateFinset y D u)
    let W := rootedSection n V (Function.updateFinset y D w)
    let R := referenceRegionalWeight n j k s b t V T D y
    Real.log (R w) - Real.log (R u) =
      b * (integerEnergy j univ U - t * integerEnergy k T U) -
      b * (integerEnergy j univ W - t * integerEnergy k T W) +
      (nextCost n s V (fun e ↦ quaternion (U e)) - nextCost n s V (fun e ↦ quaternion (W e))) := by
  intro U W R
  have hlog (v : D → SU2) :
      let X := rootedSection n V (Function.updateFinset y D v)
      Real.log (R v) = -b * (integerEnergy j univ X - t * integerEnergy k T X) +
        Real.log (SU2WilsonAveragedBlock.density n s (V, X)) := by
    intro X
    change Real.log (Real.exp _ * (Real.exp _ * SU2WilsonAveragedBlock.density n s (V, X))) = _
    rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos (Real.exp_pos _)
      (SU2WilsonAveragedBlock.density_pos n s _)).ne',
      Real.log_mul (Real.exp_pos _).ne' (SU2WilsonAveragedBlock.density_pos n s _).ne',
      Real.log_exp, Real.log_exp]
    ring
  rw [hlog, hlog, nextCost_log, nextCost_log]
  ring

/-- The literal sourced reference around a flat trial has global
second-order lower and upper envelopes with its actual force retained.
The constants do not depend on the free mask or the held phases. -/
theorem even_root_flat_reference_centered (n j k : ℕ) {β b t a : ℝ}
    (hβ : 1 ≤ β) (hlarge : 32 ≤ wilsonReserve * β) (hb : β / 2 ≤ b) (hb₁ : b ≤ β)
    (ht : 0 ≤ t) (ht₁ : t ≤ WilsonKineticResponse.sourceRate) (ha : 0 ≤ a) (ha₁ : a ≤ wilsonReserve / 8)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (Plaquette 4 n))
    (y : RootConfig n) (u w : evenRoots S → SU2) :
    let D := evenRoots S
    let U := rootedSection n V (Function.updateFinset y D u)
    let W := rootedSection n V (Function.updateFinset y D w)
    let R := referenceRegionalWeight n j k (4 * β) b t V T D y
    let L := response n (4 * β) V W (fun e ↦ relativeScore (U e) (W e) * quaternion (W e))
    (∀ p : Plaquette 4 (doubleIndex n), holonomy (fun i ↦ W (linkAt p i)) = 1) →
    (∀ l ∈ outgoingRows n D, ‖‖mean W l‖⁻¹ • mean W l - quaternion (V l)‖ ≤ a) →
    (wilsonReserve / 8) * β * distanceCost u w ≤ Real.log (R w) - Real.log (R u) - L ∧
      Real.log (R w) - Real.log (R u) - L ≤
        (24 * integerEnergyUpper + (2 : ℝ)^62) * β * distanceCost u w := by
  intro D U W R L hflat halign
  let v := Function.updateFinset y D u
  let z := Function.updateFinset y D w
  have hvz : ∀ i ∉ evenRoots S, v i = z i := by
    intro i hi
    simp [v, z, D, Function.updateFinset, hi]
  have hr := WilsonErasureReference.outgoing_radial_defect_le n D W (ε := 0) (by
    intro p _
    rw [hflat p]
    simp)
  have hnorm (l : Link 4 n) (hl : l ∈ outgoingRows n D) : (3 / 4 : ℝ) ≤ ‖mean W l‖ := by
    have h := hr l hl
    norm_num at h
    linarith only [h]
  have hker := even_root_outgoing_centered_bounds n (show 0 ≤ 4 * β by linarith) ha V S v z hvz hnorm halign
  dsimp only at hker
  rw [distanceCost_update] at hker
  change -((4 * β * a + 16) / 8) * distanceCost u w ≤
      nextCost n (4 * β) V (fun e ↦ quaternion (U e)) - nextCost n (4 * β) V (fun e ↦ quaternion (W e)) - L ∧
      _ at hker
  have hbase := even_root_flat_kinetic n j k (zero_le_one.trans hβ) hb ht ht₁ V T S y w hflat u
  have heq := log_reference_centered_eq n j k (4 * β) b t V D T y u w
  change Real.log (R w) - Real.log (R u) =
    b * (integerEnergy j univ U - t * integerEnergy k T U) -
    b * (integerEnergy j univ W - t * integerEnergy k T W) +
    (nextCost n (4 * β) V (fun e ↦ quaternion (U e)) - nextCost n (4 * β) V (fun e ↦ quaternion (W e))) at heq
  have hmass := WilsonGeneratedPeak.distanceCost_nonneg u w
  have hloss : (4 * β * a + 16) / 8 ≤ wilsonReserve / 8 * β := by
    nlinarith only [hlarge, mul_le_mul_of_nonneg_left ha₁ (zero_le_one.trans hβ)]
  constructor
  · have hlo := hker.1
    change wilsonReserve / 4 * β * distanceCost u w ≤
      b * (integerEnergy j univ U - t * integerEnergy k T U) -
      b * (integerEnergy j univ W - t * integerEnergy k T W) at hbase
    linarith only [heq, hlo, hbase, mul_le_mul_of_nonneg_right hloss hmass]
  · have hUp := hker.2
    have hact := (plaquette_chord_budgets U W).2
    dsimp only at hact
    simp only [hflat, quaternion_one, norm_quaternion_sub_one_sq, ← mul_sum] at hact
    have hd : (∑ e : Link 4 (doubleIndex n), ‖quaternion (U e) - quaternion (W e)‖ ^ 2) =
        2 * distanceCost u w := by
      change (∑ e : Link 4 (doubleIndex n), ‖quaternion (rootedSection n V v e) -
        quaternion (rootedSection n V z e)‖ ^ 2) = _
      calc
        _ = 2 * distanceCost v z := rooted_square_sum n V v z
        _ = _ := by dsimp only [v, z]; rw [distanceCost_update]
    rw [hd, ← SU2WilsonAssembly.ScaleTwo.totalAction_apply] at hact
    have hb₀ : 0 ≤ b := by linarith only [hβ, hb]
    have hE : integerEnergy j univ U ≤ 24 * integerEnergyUpper * distanceCost u w := by
      refine (integerEnergy_upper j U).trans ?_
      have hq := mul_le_mul_of_nonneg_left (show SU2WilsonAssembly.ScaleTwo.totalAction _ U ≤
        24 * distanceCost u w by linarith only [hact]) integerEnergyUpper_pos.le
      exact hq.trans_eq (by ring)
    have hkin := mul_le_mul_of_nonneg_left hE hb₀
    have hβkin := mul_le_mul_of_nonneg_right hb₁ (show 0 ≤ 24 * integerEnergyUpper * distanceCost u w by
      positivity [integerEnergyUpper_pos, hmass])
    have hz := mul_nonneg (mul_nonneg hb₀ ht) (integerEnergy_nonneg k T U)
    have hconst : (2 : ℝ)^59 * (4 * β + 1) + (4 * β * a + 16) / 8 ≤ (2 : ℝ)^62 * β := by
      have hreserve : wilsonReserve ≤ 1 := by norm_num [wilsonReserve]
      norm_num only [show (2 : ℝ)^59 = 576460752303423488 by norm_num,
        show (2 : ℝ)^62 = 4611686018427387904 by norm_num]
      nlinarith only [hβ, hreserve, mul_le_mul_of_nonneg_left (show a ≤ 1 by linarith only [hreserve, ha₁])
        (zero_le_one.trans hβ)]
    rw [integer_energy_eq_zero_of_flat j univ W hflat, integer_energy_eq_zero_of_flat k T W hflat] at heq
    linarith only [heq, hUp, hkin, hβkin, hz, mul_le_mul_of_nonneg_right hconst hmass]

/-- At a flat trial whose retained force vanishes on the varied roots, the
literal uncut reference integral is bounded in both directions by thermal
products about that trial. The trial value is included on both sides. -/
theorem even_root_flat_reference_partition (n j k : ℕ) {β b t a : ℝ}
    (hβ : 1 ≤ β) (hlarge : 32 ≤ wilsonReserve * β) (hb : β / 2 ≤ b) (hb₁ : b ≤ β)
    (ht : 0 ≤ t) (ht₁ : t ≤ WilsonKineticResponse.sourceRate) (ha : 0 ≤ a) (ha₁ : a ≤ wilsonReserve / 8)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (Plaquette 4 n))
    (y : RootConfig n) (w : evenRoots S → SU2) :
    let D := evenRoots S
    let U (u : D → SU2) := rootedSection n V (Function.updateFinset y D u)
    let W := U w
    let R := referenceRegionalWeight n j k (4 * β) b t V T D y
    let p := SU2WilsonBlockIntegration.Thermal.laplace
    (∀ q : Plaquette 4 (doubleIndex n), holonomy (fun i ↦ W (linkAt q i)) = 1) →
    (∀ l ∈ outgoingRows n D, ‖‖mean W l‖⁻¹ • mean W l - quaternion (V l)‖ ≤ a) →
    (∀ u, response n (4 * β) V W (fun e ↦ relativeScore (U u e) (W e) * quaternion (W e)) = 0) →
    R w * p ((24 * integerEnergyUpper + (2 : ℝ)^62) * β) ^ D.card ≤ (∫ u : D → SU2, R u) ∧
      (∫ u : D → SU2, R u) ≤ R w * p (wilsonReserve / 8 * β) ^ D.card := by
  intro D U W R p hflat halign hstationary
  let C : ℝ := (24 * integerEnergyUpper + (2 : ℝ)^62) * β
  let c : ℝ := wilsonReserve / 8 * β
  have hbound (u : D → SU2) : c * distanceCost u w ≤
      Real.log (R w) - Real.log (R u) ∧
      Real.log (R w) - Real.log (R u) ≤ C * distanceCost u w := by
    have h := even_root_flat_reference_centered n j k hβ hlarge hb hb₁ ht ht₁ ha ha₁
      V T S y u w hflat halign
    change _ ≤ Real.log (R w) - Real.log (R u) - response n (4 * β) V W
      (fun e ↦ relativeScore (U u e) (W e) * quaternion (W e)) ∧
      Real.log (R w) - Real.log (R u) - response n (4 * β) V W
      (fun e ↦ relativeScore (U u e) (W e) * quaternion (W e)) ≤ _ at h
    simpa only [hstationary u, sub_zero] using h
  have hpos (u : D → SU2) : 0 < R u := referenceRegionalWeight_pos n j k (4 * β) b t V T D y u
  let F (r : ℝ) (u : D → SU2) := R w * Real.exp (-r * distanceCost u w)
  have hcF (r : ℝ) : Integrable (F r) volume := by
    apply CompactTransferGap.IntegralKernel.integrable_continuous_fun volume
    have hd : Continuous (fun u : D → SU2 => distanceCost u w) := by
      unfold distanceCost
      apply continuous_finsetSum
      intro i _
      have hp : Continuous (fun u : D → SU2 => u i * (w i)⁻¹) := (continuous_apply i).mul continuous_const
      exact SU2WilsonBlockIntegration.potential.continuous.comp hp
    have h := (hd.const_mul (-r)).rexp.const_mul (R w)
    exact h
  have hR : Integrable (fun u : D → SU2 ↦ R u) volume :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun volume R.continuous
  have hh (r : ℝ) (u : D → SU2) :
      Real.exp (Real.log (R w) - r * distanceCost u w) = F r u := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (hpos w)]
    simp only [F, neg_mul]
  have hf (u : D → SU2) : F C u ≤ R u ∧ R u ≤ F c u := by
    constructor
    · rw [← hh, ← Real.exp_log (hpos u)]
      exact Real.exp_le_exp.mpr (by linarith only [(hbound u).2])
    · rw [← hh, ← Real.exp_log (hpos u)]
      exact Real.exp_le_exp.mpr (by linarith only [(hbound u).1])
  have hi (r : ℝ) : (∫ u : D → SU2, F r u) = R w * p r ^ D.card := by
    unfold F
    rw [integral_const_mul, integral_exp_distanceCost, Fintype.card_coe]
  have hlo := integral_mono (hcF C) hR fun u ↦ (hf u).1
  have hhi := integral_mono hR (hcF c) fun u ↦ (hf u).2
  rw [hi] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- Exact unit alignment makes the outgoing group-tangent force vanish. -/
theorem aligned_response_eq_zero (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (V : Field n)
    (u w : RootConfig n) (halign : ∀ l, mean (rootedSection n V w) l = quaternion (V l)) :
    let U := rootedSection n V u
    let W := rootedSection n V w
    response n s V W (fun e ↦ relativeScore (U e) (W e) * quaternion (W e)) = 0 := by
  intro U W
  let F (r : ℝ) := nextCost n s V (fun e ↦ quaternion (rootedSection n V (rootCurve u w r) e))
  have hrow (c : RootConfig n) (l : Link 4 n) :
      relativeKernelCost s (mean (rootedSection n V c) l) (V l) ≥ 0 := by
    apply le_trans _ (relativeKernelCost_ge hs (norm_mean_le _ l) (V l))
    exact mul_nonneg hs (sub_nonneg.mpr (abs_le.mp (abs_pairing_le (V l) _)).2)
  have hnonneg (r : ℝ) : 0 ≤ F r := by
    unfold F nextCost
    simpa only [pairMean_rooted] using (sum_nonneg fun l (_ : l ∈ (univ : Finset (Link 4 n))) ↦ hrow (rootCurve u w r) l)
  have hzero : F 0 = 0 := by
    unfold F nextCost
    rw [rootCurve_zero]
    simp only [← pairMean_rooted n V w, halign, relativeKernelCost_eq, norm_quaternion, pairing,
      real_inner_self_eq_norm_sq, one_pow, sub_self, mul_zero, zero_add]
    simp [radialRemainder]
  have hmin : IsLocalMin F 0 := Filter.Eventually.of_forall fun r ↦ hzero.le.trans (hnonneg r)
  exact hmin.hasDerivAt_eq_zero (nextCost_curve_derivative n s V u w)

end Mettapedia.QuantumTheory.YangMills.WilsonErasureCenter
