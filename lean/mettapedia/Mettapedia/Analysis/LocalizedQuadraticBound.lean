/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds for a quadratic row restricted to a set

An absolute contact row with bounded row and column sums charges
an interior square budget and an explicit weighted exterior term.
It also bounds the cost of combining small and large amplitudes
after choosing a band that carries little squared mass.
-/

open Finset
set_option autoImplicit false

namespace Mettapedia.Analysis.LocalizedQuadraticBound

/-- Restrict the first coordinate of the quadratic row to a set,
keeping the exterior column contribution with its actual weights. -/
theorem sum_mul_le_mass_add_exterior {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Finset ι) (K : ι → ι → ℝ) (z : ι → ℝ) {J : ℝ}
    (hK : ∀ i j, 0 ≤ K i j)
    (hrow : ∀ i ∈ B, (∑ j, K i j) ≤ J)
    (hcol : ∀ j ∈ B, (∑ i ∈ B, K i j) ≤ J) :
    (∑ i ∈ B, ∑ j, K i j * (z i * z j)) ≤
      J * (∑ i ∈ B, z i ^ 2) +
        (1 / 2) * (∑ i ∈ B, ∑ j ∈ univ \ B, K i j * z j ^ 2) := by
  have hpair :
      2 * (∑ i ∈ B, ∑ j, K i j * (z i * z j)) ≤
        (∑ i ∈ B, ∑ j, K i j * z i ^ 2) +
          (∑ i ∈ B, ∑ j, K i j * z j ^ 2) := by
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    have h := mul_nonneg (hK i j) (sq_nonneg (z i - z j))
    nlinarith only [h]
  have hfirst : (∑ i ∈ B, ∑ j, K i j * z i ^ 2) ≤ J * (∑ i ∈ B, z i ^ 2) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow i hi) (sq_nonneg (z i))
  have hsecond :
      (∑ i ∈ B, ∑ j ∈ B, K i j * z j ^ 2) ≤ J * (∑ j ∈ B, z j ^ 2) := by
    rw [sum_comm, mul_sum]
    apply sum_le_sum
    intro j hj
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hcol j hj) (sq_nonneg (z j))
  have hsplit :
      (∑ i ∈ B, ∑ j, K i j * z j ^ 2) =
        (∑ i ∈ B, ∑ j ∈ univ \ B, K i j * z j ^ 2) +
        (∑ i ∈ B, ∑ j ∈ B, K i j * z j ^ 2) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    exact (sum_sdiff (subset_univ B)).symm
  linarith only [hpair, hfirst, hsecond, hsplit]

section Amplitudes

variable {ι : Type*} [Fintype ι]

/-- The squared mass on a finite set of coordinates. -/
def squaredMass (a : ι → ℝ) (S : Finset ι) : ℝ := ∑ i ∈ S, a i ^ 2

/-- A half-open band of amplitudes. -/
noncomputable def amplitudeBand (a : ι → ℝ) (lower upper : ℝ) : Finset ι :=
  univ.filter (fun i ↦ lower < a i ∧ a i ≤ upper)

/-- Among finitely many successive geometric bands, one carries at
most the average squared mass. -/
theorem exists_small_amplitudeBand (a : ι → ℝ) {N : ℕ} (hN : 0 < N)
    {r q : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) (hq₁ : q ≤ 1) :
    ∃ j : Fin N,
      squaredMass a (amplitudeBand a (r * q ^ (j.val + 1)) (r * q ^ j.val)) ≤
        squaredMass a univ / N := by
  classical
  let radius (j : ℕ) := r * q ^ j
  have hmono : Antitone radius := fun _ _ h ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq hq₁ h) hr
  let reads (i : ι) (j : Fin N) := radius (j.val + 1) < a i ∧ a i ≤ radius j.val
  have hcard (i : ι) : (univ.filter (reads i)).card ≤ 1 := by
    rw [card_le_one]
    intro j hj k hk
    have hj' := (mem_filter.mp hj).2
    have hk' := (mem_filter.mp hk).2
    rcases lt_trichotomy j.val k.val with h | h | h
    · exact False.elim (not_lt_of_ge (hk'.2.trans (hmono (Nat.succ_le_of_lt h))) hj'.1)
    · exact Fin.ext h
    · exact False.elim (not_lt_of_ge (hj'.2.trans (hmono (Nat.succ_le_of_lt h))) hk'.1)
  let masses (j : Fin N) := squaredMass a (amplitudeBand a (radius (j.val + 1)) (radius j.val))
  have hsum : (∑ j, masses j) ≤ squaredMass a univ := by
    simp only [masses, squaredMass, amplitudeBand, sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    change (∑ j, if reads i j then a i ^ 2 else 0) ≤ a i ^ 2
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left (sq_nonneg (a i)) (by exact_mod_cast hcard i)
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  let _ : NeZero N := ⟨hN.ne'⟩
  change ∃ j, masses j ≤ squaredMass a univ / N
  by_contra! h
  have hlt := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (Fin N)).Nonempty)
    (fun j _ ↦ h j)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm,
    div_mul_cancel₀ _ hNr.ne'] at hlt
  exact (not_lt_of_ge hsum) hlt

private lemma part_row_le {T : Finset ι} {k : ι → ℝ} {J : ℝ}
    (hk : ∀ j, 0 ≤ k j) (hrow : (∑ j, k j) ≤ J) :
    (∑ j ∈ T, k j) ≤ J :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun j _ _ ↦ hk j)).trans hrow

private lemma pair_le_young (x y : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    x * y ≤ x ^ 2 / (4 * δ) + δ * y ^ 2 := by
  have hd : 0 < 4 * δ := by linarith
  apply le_of_mul_le_mul_right _ hd
  rw [add_mul, div_mul_cancel₀ _ hd.ne']
  nlinarith only [sq_nonneg (x - 2 * δ * y)]

/-- Combine the lower estimates at small and large amplitudes. A bounded
absolute interaction row pays both the gap between the two ranges and
the error of removing one intermediate band. -/
theorem coercive_of_amplitude_bands [DecidableEq ι] (a : ι → ℝ) (K : ι → ι → ℝ)
    (E : Finset ι → ℝ) {N : ℕ} (hN : 0 < N) {r q c B J δ : ℝ}
    (hr : 0 ≤ r) (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hc : 0 ≤ c) (hδ : 0 < δ)
    (ha : ∀ i, 0 ≤ a i) (hK : ∀ i j, 0 ≤ K i j)
    (hrow : ∀ i, (∑ j, K i j) ≤ J) (hcol : ∀ j, (∑ i, K i j) ≤ J)
    (hdiag : ∀ S, -(B * squaredMass a S) ≤ E S)
    (hmixed : ∀ {S T}, Disjoint S T →
      E S + E T - (∑ i ∈ S, ∑ j ∈ T, K i j * (a i * a j)) ≤ E (S ∪ T))
    (hgain : ∀ j : Fin N,
      c * squaredMass a univ -
        B * squaredMass a (amplitudeBand a (r * q ^ (j.val + 1)) (r * q ^ j.val)) ≤
        E (univ.filter (fun i ↦ r * q ^ j.val < a i)) +
          E (univ.filter (fun i ↦ a i ≤ r * q ^ (j.val + 1))))
    (hqcost : J * q ≤ c / 8) (hδcost : J * δ ≤ c / 8)
    (hcount : 2 * B + J / (4 * δ) ≤ (N : ℝ) * (c / 8)) :
    (c / 2) * squaredMass a univ ≤ E univ := by
  obtain ⟨j, hj⟩ := exists_small_amplitudeBand a hN hr hq hq₁
  let upper := r * q ^ j.val
  let lower := r * q ^ (j.val + 1)
  have hlower : lower = q * upper := by dsimp [lower, upper]; rw [pow_succ]; ring
  have hthreshold : lower ≤ upper := by
    rw [hlower]
    exact mul_le_of_le_one_left (mul_nonneg hr (pow_nonneg hq _)) hq₁
  let S := univ.filter (fun i ↦ upper < a i)
  let T := univ.filter (fun i ↦ a i ≤ lower)
  let M := amplitudeBand a lower upper
  have hs i (hi : i ∈ S) : upper < a i := (mem_filter.mp hi).2
  have ht i (hi : i ∈ T) : a i ≤ lower := (mem_filter.mp hi).2
  have hm i (hi : i ∈ M) : lower < a i ∧ a i ≤ upper := (mem_filter.mp hi).2
  have hST : Disjoint S T := disjoint_left.mpr (fun i hi hj' ↦
    not_lt_of_ge ((ht i hj').trans hthreshold) (hs i hi))
  have hM : Disjoint M (S ∪ T) := disjoint_left.mpr (by
    intro i hi hj'
    rcases mem_union.mp hj' with hj' | hj'
    · exact not_lt_of_ge (hm i hi).2 (hs i hj')
    · exact not_lt_of_ge (ht i hj') (hm i hi).1)
  have htotal : M ∪ (S ∪ T) = univ := by
    apply eq_univ_of_forall
    intro i
    by_cases hu : upper < a i
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hu⟩))
    by_cases hl : a i ≤ lower
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hl⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, lt_of_not_ge hl, le_of_not_gt hu⟩)
  have hmass (I : Finset ι) : squaredMass a I ≤ squaredMass a univ :=
    sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun i _ _ ↦ sq_nonneg (a i))
  have hmass₀ (I : Finset ι) : 0 ≤ squaredMass a I := sum_nonneg (fun i _ ↦ sq_nonneg (a i))
  have hfar : (∑ i ∈ S, ∑ k ∈ T, K i k * (a i * a k)) ≤
      (c / 8) * squaredMass a univ := by
    calc
      _ ≤ ∑ i ∈ S, ∑ k ∈ T, K i k * (q * a i ^ 2) := by
        apply sum_le_sum
        intro i hi
        apply sum_le_sum
        intro k hk
        have hratio : a k ≤ q * a i := (ht k hk).trans (hlower.le.trans
          (mul_le_mul_of_nonneg_left (hs i hi).le hq))
        apply mul_le_mul_of_nonneg_left _ (hK i k)
        calc
          a i * a k ≤ a i * (q * a i) := mul_le_mul_of_nonneg_left hratio (ha i)
          _ = q * a i ^ 2 := by ring
      _ ≤ (J * q) * squaredMass a S := by
        rw [squaredMass, mul_sum]
        apply sum_le_sum
        intro i _
        rw [← sum_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (part_row_le (hK i) (hrow i))
          (mul_nonneg hq (sq_nonneg _))
      _ ≤ _ := mul_le_mul hqcost (hmass S) (hmass₀ S) (div_nonneg hc (by norm_num))
  have hmedium : (∑ i ∈ M, ∑ k ∈ S ∪ T, K i k * (a i * a k)) ≤
      (J / (4 * δ)) * squaredMass a M + (c / 8) * squaredMass a univ := by
    calc
      _ ≤ ∑ i ∈ M, ∑ k ∈ S ∪ T, K i k * (a i ^ 2 / (4 * δ) + δ * a k ^ 2) := by
        apply sum_le_sum
        intro i _
        apply sum_le_sum
        intro k _
        exact mul_le_mul_of_nonneg_left (pair_le_young (a i) (a k) hδ) (hK i k)
      _ ≤ (J / (4 * δ)) * squaredMass a M + (J * δ) * squaredMass a (S ∪ T) := by
        simp only [mul_add, sum_add_distrib]
        apply add_le_add
        · rw [squaredMass, mul_sum]
          apply sum_le_sum
          intro i _
          rw [← sum_mul]
          calc
            _ ≤ J * (a i ^ 2 / (4 * δ)) := mul_le_mul_of_nonneg_right
              (part_row_le (hK i) (hrow i)) (div_nonneg (sq_nonneg _) (by linarith))
            _ = _ := by ring
        · rw [sum_comm, squaredMass, mul_sum]
          apply sum_le_sum
          intro k _
          rw [← sum_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_right (part_row_le (fun i ↦ hK i k) (hcol k))
            (mul_nonneg hδ.le (sq_nonneg _))
      _ ≤ _ := add_le_add le_rfl
        (mul_le_mul hδcost (hmass (S ∪ T)) (hmass₀ _) (div_nonneg hc (by norm_num)))
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hsmall : (2 * B + J / (4 * δ)) * squaredMass a M ≤
      (c / 8) * squaredMass a univ := by
    have hmN := (le_div_iff₀ hNr).mp hj
    calc
      _ ≤ (N : ℝ) * (c / 8) * squaredMass a M := mul_le_mul_of_nonneg_right hcount (hmass₀ _)
      _ = (c / 8) * (squaredMass a M * N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmN (div_nonneg hc (by norm_num))
  have hlowHigh : c * squaredMass a univ - B * squaredMass a M ≤ E S + E T := hgain j
  have hstep₁ := hmixed hST
  have hstep₂ := hmixed hM
  rw [htotal] at hstep₂
  linarith only [hstep₁, hstep₂, hlowHigh, hdiag M, hfar, hmedium, hsmall,
    mul_nonneg hc (hmass₀ univ)]

end Amplitudes

end Mettapedia.Analysis.LocalizedQuadraticBound
