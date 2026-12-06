/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.MaxwellCellBoundary

/-!
# Axial stationary profiles in the one-step Maxwell marginal

The explicit even and odd fine amplitudes solve the complete one-step
quadratic problem for an axial coarse profile. The coarse force is its
unmodified scalar second difference. On any region of affine slope,
freeing the coarse links in addition to all fine links leaves the
profile a global minimizer.
-/

noncomputable section
set_option autoImplicit false
open Finset

namespace Mettapedia.QuantumTheory.YangMills.WilsonAxialBoundary

open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open MaxwellRootChartCalibration

def laplacian {ι : Type*} [AddGroup ι] [One ι] (h : ι → ℝ) (x : ι) : ℝ :=
  2 * h x - h (x - 1) - h (x + 1)

def coarseProfile {ι : Type*} [AddGroup ι] [One ι] (c : ℝ) (h : ι → ℝ) (x : ι) : ℝ :=
  h x + c * laplacian h x

/-- The profile construction preserves a strict margin below the upper
cutoff when the slopes are bounded and the noise coefficient is at most
one sixth. -/
theorem coarseProfile_step_le {ι : Type*} [AddCommGroup ι] [One ι]
    (h : ι → ℝ) {c M : ℝ} (hc : 0 ≤ c) (hh : ∀ x, |h (x + 1) - h x| ≤ M) (x : ι) :
    |coarseProfile c h (x + 1) - coarseProfile c h x| ≤ (1 + 4*c)*M := by
  let g (y : ι) := h (y+1) - h y
  have he : coarseProfile c h (x+1) - coarseProfile c h x =
      g x + c*(2*g x - g (x-1) - g (x+1)) := by
    simp only [coarseProfile, laplacian, g, add_sub_cancel_right, sub_add_cancel]
    ring
  have hs (a b : ℝ) : |a-b| ≤ |a|+|b| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
  have ht : |2*g x - g (x-1) - g (x+1)| ≤ 4*M := by
    calc
      _ ≤ |2*g x - g (x-1)| + |g (x+1)| := hs _ _
      _ ≤ 2*|g x|+|g (x-1)|+|g (x+1)| := by
        have h₁ := hs (2*g x) (g (x-1))
        rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))] at h₁
        linarith only [h₁]
      _ ≤ _ := by linarith only [hh x, hh (x-1), hh (x+1)]
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg hc]
  linarith only [hh x, mul_le_mul_of_nonneg_left ht hc]

/-- The stationary affine part retains its exact slope under coarse
profile construction. -/
theorem coarseProfile_step_eq_of_affine {ι : Type*} [AddCommGroup ι] [One ι]
    (h : ι → ℝ) (c a : ℝ) (x : ι)
    (h₀ : h x - h (x-1) = a) (h₁ : h (x+1) - h x = a)
    (h₂ : h (x+1+1) - h (x+1) = a) :
    laplacian h x = 0 ∧ coarseProfile c h (x+1) - coarseProfile c h x = a := by
  have hz : laplacian h x = 0 := by unfold laplacian; linarith only [h₀,h₁]
  have hz' : laplacian h (x+1) = 0 := by
    simp only [laplacian, add_sub_cancel_right]
    linarith only [h₁,h₂]
  exact ⟨hz, by simp only [coarseProfile,hz,hz',mul_zero,add_zero,h₁]⟩

private def fineSlot {n : ℕ} (x : ZMod (n + 3)) (b : Fin 2) :
    ZMod (doubleIndex n + 3) :=
  doubleCoordinate n x + (b.val : ZMod (doubleIndex n + 3))

private lemma val_fineSlot {n : ℕ} (x : ZMod (n + 3)) (b : Fin 2) :
    (fineSlot x b).val = 2 * x.val + b.val := by
  change (MaxwellAveragedBlock.cellPoint (d := 1) (n := n) (fun _ => x) (fun _ => b)
    0).val = _
  exact MaxwellAveragedBlock.val_cellPoint _ _ _

private lemma half_fineSlot {n : ℕ} (x : ZMod (n + 3)) (b : Fin 2) :
    halfCoordinate n (fineSlot x b) = x := by
  apply ZMod.val_injective
  rw [val_halfCoordinate, val_fineSlot]
  omega

private lemma fineSlot_cases {n : ℕ} (z : ZMod (doubleIndex n + 3)) :
    ∃ x : ZMod (n + 3), ∃ b : Fin 2, z = fineSlot x b := by
  refine ⟨halfCoordinate n z, ⟨z.val % 2, by omega⟩, ?_⟩
  apply ZMod.val_injective
  rw [val_fineSlot]
  change z.val = 2 * (halfCoordinate n z).val + z.val % 2
  rw [val_halfCoordinate]
  omega

private lemma double_one (n : ℕ) : doubleCoordinate n 1 = 2 := by
  simpa using doubleCoordinate_intCast n 1

private lemma fineSlot_zero_succ {n : ℕ} (x : ZMod (n + 3)) :
    fineSlot x 0 + 1 = fineSlot x 1 := by simp [fineSlot]

private lemma fineSlot_one_succ {n : ℕ} (x : ZMod (n + 3)) :
    fineSlot x 1 + 1 = fineSlot (x + 1) 0 := by
  simp only [fineSlot, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    add_zero, map_add, double_one]
  ring

private lemma fineSlot_zero_pred {n : ℕ} (x : ZMod (n + 3)) :
    fineSlot x 0 - 1 = fineSlot (x - 1) 1 := by
  apply sub_eq_iff_eq_add.mpr
  rw [fineSlot_one_succ, sub_add_cancel]

private lemma fineSlot_one_pred {n : ℕ} (x : ZMod (n + 3)) :
    fineSlot x 1 - 1 = fineSlot x 0 := by
  exact sub_eq_of_eq_add (fineSlot_zero_succ x).symm

def fineProfile {n : ℕ} (h : ZMod (n + 3) → ℝ) (z : ZMod (doubleIndex n + 3)) : ℝ :=
  let x := halfCoordinate n z
  if z.val % 2 = 0 then (3 * h x + h (x - 1)) / 8
  else (3 * h x + h (x + 1)) / 8

private lemma fineProfile_zero {n : ℕ} (h : ZMod (n + 3) → ℝ) (x : ZMod (n + 3)) :
    fineProfile h (fineSlot x 0) = (3 * h x + h (x - 1)) / 8 := by
  simp [fineProfile, half_fineSlot, val_fineSlot]

private lemma fineProfile_one {n : ℕ} (h : ZMod (n + 3) → ℝ) (x : ZMod (n + 3)) :
    fineProfile h (fineSlot x 1) = (3 * h x + h (x + 1)) / 8 := by
  simp [fineProfile, half_fineSlot, val_fineSlot, Nat.add_mod]

theorem fineProfile_laplacian {n : ℕ} (h : ZMod (n + 3) → ℝ)
    (z : ZMod (doubleIndex n + 3)) :
    laplacian (fineProfile h) z = laplacian h (halfCoordinate n z) / 8 := by
  obtain ⟨x, b, rfl⟩ := fineSlot_cases z
  have hb : b = 0 ∨ b = 1 := by omega
  rcases hb with rfl | rfl
  · rw [laplacian, laplacian, half_fineSlot, fineSlot_zero_pred, fineSlot_zero_succ,
      fineProfile_zero, fineProfile_one, fineProfile_one, sub_add_cancel]
    ring
  · rw [laplacian, laplacian, half_fineSlot, fineSlot_one_pred, fineSlot_one_succ,
      fineProfile_zero, fineProfile_one, fineProfile_zero, add_sub_cancel_right]
    ring

/-- The coarse Laplacian correction cancels within an even-odd fine pair.
The reverse mean there reads the centered coarse first difference. -/
theorem coarseProfile_fineProfile_even_step {n : ℕ} (h : ZMod (n + 3) → ℝ)
    (c : ℝ) (x : ZMod (n + 3)) :
    coarseProfile c (fineProfile h) (doubleCoordinate n x + 1) -
        coarseProfile c (fineProfile h) (doubleCoordinate n x) =
      (h (x + 1) - h (x - 1)) / 8 := by
  have h₀ : fineSlot x 0 = doubleCoordinate n x := by simp [fineSlot]
  have h₁ : fineSlot x 1 = doubleCoordinate n x + 1 := by simp [fineSlot]
  rw [← h₁, ← h₀]
  simp only [coarseProfile, fineProfile_laplacian, half_fineSlot,
    fineProfile_one, fineProfile_zero]
  ring

def axisOne {n : ℕ} (h : ZMod (n + 3) → ℝ) (l : Link 4 n) : ℝ :=
  if l.2 = 1 then h (l.1 0) else 0

private lemma axisOne_adjoint {n : ℕ} (h : ZMod (n + 3) → ℝ) (l : Link 4 n) :
    curlAdjoint (axisOne h) l = axisOne (laplacian h) l := by
  obtain ⟨x, μ⟩ := l
  fin_cases μ <;>
    norm_num [curlAdjoint, Fin.sum_univ_four, curlAt, axisOne, laplacian, step,
      Pi.add_apply, Pi.sub_apply, show (2 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide,
      show (0 : Fin 4) ≠ 3 by decide]
  ring

private lemma axisOne_block {n : ℕ} (h : ZMod (n + 3) → ℝ) (l : Link 4 n) :
    MaxwellAveragedBlock.block (axisOne (fineProfile h)) l =
      axisOne (fun x => h x - laplacian h x / 8) l := by
  obtain ⟨x, μ⟩ := l
  by_cases hm : μ = 1
  · subst μ
    have hsum (ε : MaxwellAveragedBlock.Cell 4) :
        fineProfile h (MaxwellAveragedBlock.cellPoint x ε 0) =
          if ε 0 = 0 then (3*h (x 0)+h (x 0-1))/8 else (3*h (x 0)+h (x 0+1))/8 := by
      change fineProfile h (fineSlot (x 0) (ε 0)) = _
      have he : ε 0 = 0 ∨ ε 0 = 1 := by omega
      rcases he with he | he
      · simp only [he, ite_true, fineProfile_zero]
      · simp only [he, show (1 : Fin 2) ≠ 0 by decide, ite_false, fineProfile_one]
    have hcard (b : Fin 2) :
        (univ.filter (fun ε : MaxwellAveragedBlock.Cell 4 => ε 0 = b)).card = 8 := by
      fin_cases b <;> decide +kernel
    simp only [MaxwellAveragedBlock.block, axisOne, ite_true,
      Pi.add_apply, show (step (1 : Fin 4) : Site 4 (doubleIndex n)) 0 = 0 by simp [step],
      add_zero, hsum]
    simp_rw [← mul_two, ← Finset.sum_mul]
    rw [Finset.sum_ite]
    rw [show univ.filter (fun ε : MaxwellAveragedBlock.Cell 4 => ¬ ε 0 = 0) =
        univ.filter (fun ε : MaxwellAveragedBlock.Cell 4 => ε 0 = 1) by
      ext ε; simp only [mem_filter, mem_univ, true_and]; omega]
    simp only [sum_const, nsmul_eq_mul, hcard, Nat.cast_ofNat]
    unfold laplacian
    ring
  · simp [MaxwellAveragedBlock.block, axisOne, hm]

private lemma axisOne_block_laplacian {n : ℕ} (h : ZMod (n + 3) → ℝ) (l : Link 4 n) :
    MaxwellAveragedBlock.block (axisOne (laplacian (fineProfile h))) l =
      axisOne (fun x => laplacian h x / 4) l := by
  obtain ⟨x, μ⟩ := l
  by_cases hm : μ = 1
  · subst μ
    have hc : Fintype.card (MaxwellAveragedBlock.Cell 4) = 16 := by decide
    simp only [MaxwellAveragedBlock.block, axisOne, ite_true, fineProfile_laplacian,
      show (step (1 : Fin 4) : Site 4 (doubleIndex n)) 0 = 0 by simp [step],
      Pi.add_apply, add_zero]
    change (1/16:ℝ) * (∑ ε : MaxwellAveragedBlock.Cell 4,
      (laplacian h (halfCoordinate n (fineSlot (x 0) (ε 0))) / 8 +
        laplacian h (halfCoordinate n (fineSlot (x 0) (ε 0))) / 8)) = _
    simp only [half_fineSlot, sum_const, card_univ, hc, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  · simp [MaxwellAveragedBlock.block, axisOne, hm]

private lemma axisOne_coarseProfile {n : ℕ} (c : ℝ) (h : ZMod (n + 3) → ℝ) :
    axisOne (coarseProfile c h) = axisOne h + c • axisOne (laplacian h) := by
  funext l
  by_cases hl : l.2 = 1 <;> simp [axisOne, coarseProfile, hl]

/-- The multilevel recurrence for the axial mismatch at width four.
The next profile coefficient is `1/8 + c/4`. -/
theorem block_profile_residual {n : ℕ} (h : ZMod (n + 3) → ℝ) (c : ℝ) (l : Link 4 n) :
    MaxwellAveragedBlock.block (axisOne (coarseProfile c (fineProfile h))) l -
      axisOne (coarseProfile (1/8 + c/4) h) l =
      axisOne (fun x => -laplacian h x / 4) l := by
  rw [axisOne_coarseProfile c (fineProfile h), MaxwellAveragedAnchors.block_add, block_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, axisOne_block, axisOne_block_laplacian]
  unfold axisOne coarseProfile
  split_ifs <;> ring

/-- The coarse linear term of the joint quadratic form at its axial
minimizer over the fine modes. -/
theorem joint_softCost_tangent_le {n : ℕ} (h : ZMod (n + 3) → ℝ)
    (C : Link 4 n → ℝ) (A : Link 4 (doubleIndex n) → ℝ) :
    softCost (axisOne (coarseProfile (1/8) h)) (axisOne (fineProfile h)) +
      2 * ∑ l, axisOne (laplacian h) l * (C l - axisOne (coarseProfile (1/8) h) l) ≤ softCost C A := by
  let a := axisOne (fineProfile h)
  let c := axisOne (coarseProfile (1/8) h)
  let f := MaxwellAveragedBlock.block a - c
  let d := A - a
  let v := C - c
  have hres (l : Link 4 n) : f l = axisOne (fun x => -laplacian h x / 4) l := by
    have h0 : coarseProfile 0 (fineProfile h) = fineProfile h := by
      funext x
      simp [coarseProfile]
    simpa only [f, a, c, Pi.sub_apply, h0, zero_div, add_zero]
      using block_profile_residual h 0 l
  have hstat : MaxwellCellBoundary.StationaryOn univ c a := by
    rintro ⟨x, μ⟩ _
    change curlAdjoint (axisOne (fineProfile h)) (x, μ) +
        1/4*(f (halfLink (x, μ)) + f (halfLink (x-step μ, μ))) = 0
    rw [axisOne_adjoint, hres, hres]
    by_cases hm : μ = 1
    · subst μ
      simp [axisOne, fineProfile_laplacian, halfLink, Pi.sub_apply, step]
      ring
    · simp [axisOne, halfLink, hm]
  have hfine :
      (∑ p, curl a p * curl d p) + 4 * ∑ l, f l * MaxwellAveragedBlock.block d l = 0 := by
    rw [curl_pairing, block_pairing]
    rw [← mul_assoc, mul_sum, ← sum_add_distrib]
    apply sum_eq_zero
    intro l hl
    have hs := hstat l hl
    change curlAdjoint a l + 1/4*(f (halfLink l)+f (halfLink (l.1-step l.2,l.2)))=0 at hs
    linear_combination d l * hs
  have hcoarse : (∑ l, f l * v l) = -(1/4:ℝ) * ∑ l, axisOne (laplacian h) l * v l := by
    rw [mul_sum]
    apply sum_congr rfl
    intro l _
    rw [hres l]
    by_cases hm : l.2 = 1 <;> simp [axisOne, hm]
    ring
  have hA : A = a + d := by unfold d; abel
  have hf : MaxwellAveragedBlock.block A - C = f + (MaxwellAveragedBlock.block d - v) := by
    rw [hA, MaxwellAveragedAnchors.block_add]
    dsimp only [f, v]
    abel
  change softCost c a + 2 * (∑ l, axisOne (laplacian h) l * v l) ≤ softCost C A
  unfold softCost
  rw [hf, mass_add, hA, energy_add]
  have hrow : (∑ l, f l * (MaxwellAveragedBlock.block d - v) l) =
      (∑ l, f l * MaxwellAveragedBlock.block d l) +
        (1/4:ℝ) * ∑ l, axisOne (laplacian h) l * v l := by
    simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, hcoarse, neg_mul, sub_neg_eq_add]
  rw [hrow]
  linarith only [hfine, MaxwellAveragedBlock.energy_nonneg d,
    MaxwellAveragedGap.mass_nonneg (MaxwellAveragedBlock.block d - v)]

/-- The joint minimum keeps every fine mode and every selected coarse link.
Only the scalar second difference has to vanish at the free coarse links. -/
theorem joint_softCost_minimum {n : ℕ} (h : ZMod (n + 3) → ℝ)
    (S : Finset (Link 4 n)) (C : Link 4 n → ℝ)
    (A : Link 4 (doubleIndex n) → ℝ)
    (hstationary : ∀ l ∈ S, l.2 = 1 → laplacian h (l.1 0) = 0)
    (hboundary : ∀ l ∉ S, C l = axisOne (coarseProfile (1/8) h) l) :
    softCost (axisOne (coarseProfile (1/8) h)) (axisOne (fineProfile h)) ≤ softCost C A := by
  have hle := joint_softCost_tangent_le h C A
  have hzero : (∑ l, axisOne (laplacian h) l * (C l - axisOne (coarseProfile (1/8) h) l)) = 0 := by
    apply sum_eq_zero
    intro l _
    by_cases hl : l ∈ S
    · by_cases hm : l.2 = 1 <;> simp [axisOne, hm, hstationary l hl]
    · simp [hboundary l hl]
  simpa only [hzero, mul_zero, add_zero] using hle

end Mettapedia.QuantumTheory.YangMills.WilsonAxialBoundary
