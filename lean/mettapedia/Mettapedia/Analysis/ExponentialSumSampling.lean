import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extrapolating sums of unitary characters from consecutive samples

An extrapolation bound independent of frequency separation. Taking a first
difference adapted to one phase removes one term while costing at most
two on the remaining sample interval. The bound also controls an individual
positive Fourier weight from measurements of a filtered sum with an error.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.Analysis.ExponentialSumSampling

variable {ι : Type*}

def wave (s : Finset ι) (z c : ι → ℂ) (j : ℕ) : ℂ := ∑ i ∈ s, c i * z i ^ j

lemma shift (s : Finset ι) (z c : ι → ℂ) (j : ℕ) :
    wave s z c (j+1) = wave s z (fun i => c i * z i) j := by
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

lemma difference [DecidableEq ι] (s : Finset ι) (z c : ι → ℂ)
    {i : ι} (hi : i ∉ s) (j : ℕ) :
    wave (insert i s) z c (j+1) - z i * wave (insert i s) z c j =
      wave s z (fun h => c h * (z h - z i)) j := by
  simp only [wave, Finset.sum_insert hi, mul_add, Finset.mul_sum]
  rw [add_sub_add_comm, show c i * z i ^ (j + 1) - z i * (c i * z i ^ j) = 0 by
     rw [pow_succ]; ring, zero_add, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro h _
  rw [pow_succ]
  ring

/-- Only the number of terms matters. Frequencies may coincide. -/
theorem extrapolate (s : Finset ι) (z c : ι → ℂ) (hz : ∀ i ∈ s, ‖z i‖ = 1)
    (a : ℕ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ j < s.card, ‖wave s z c (a+j)‖ ≤ B) :
    ‖wave s z c 0‖ ≤ 3 ^ (a + s.card) * B := by
  classical
  induction s using Finset.induction_on generalizing a c B with
  | empty => simp [wave]; positivity
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi] at h ⊢
    have hu := hz i (Finset.mem_insert_self i s)
    induction a generalizing c with
    | zero =>
      have h₀ := h 0 (Nat.succ_pos _)
      exact h₀.trans (le_mul_of_one_le_left hb (one_le_pow₀ (by norm_num)))
    | succ a iha =>
      have ht : ‖wave (insert i s) z c 1‖ ≤ 3 ^ (a + (s.card+1)) * B := by
        rw [shift _ _ _ 0]
        apply iha
        intro j hj
        rw [← shift, show a + j + 1 = a.succ + j by omega]
        exact h j hj
      let f := fun t => c t * (z t - z i)
      have hd : ‖wave s z f 0‖ ≤ 3 ^ (a.succ + s.card) * (B+B) := by
        apply ih f (fun t ht => hz t (Finset.mem_insert_of_mem ht)) a.succ (add_nonneg hb hb)
        intro j hj
        dsimp only [f]
        rw [← difference _ _ _ hi]
        apply (norm_sub_le _ _).trans
        rw [norm_mul, hu, one_mul, add_assoc]
        exact add_le_add (h (j+1) (by omega)) (h j (by omega))
      have he : z i * wave (insert i s) z c 0 =
          wave (insert i s) z c 1 - wave s z f 0 := by
        dsimp only [f]
        rw [← difference _ _ _ hi]
        ring
      rw [← one_mul ‖wave _ _ _ _‖, ← hu, ← norm_mul, he]
      apply (norm_sub_le _ _).trans
      rw [show a.succ + (s.card + 1) = a + (s.card + 1) + 1 by omega, pow_succ]
      rw [show a.succ + s.card = a + (s.card + 1) by omega] at hd
      linarith

/-- A nonnegative response to one centered second difference. -/
def gain (z : ℂ) : ℝ := (1 - z.re) / 2

lemma gain_mem {z : ℂ} (hz : ‖z‖ = 1) : 0 ≤ gain z ∧ gain z ≤ 1 := by
  have hp := Complex.re_le_norm z
  have hm := Complex.re_le_norm (-z)
  rw [Complex.neg_re, norm_neg] at hm
  unfold gain
  constructor <;> linarith

open scoped ComplexConjugate

lemma gain_eq {z : ℂ} (hz : ‖z‖ = 1) :
    (gain z : ℂ) = (2 - z - z⁻¹) / 4 := by
  have h : conj z = z⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have he := Complex.add_conj z
  rw [h] at he
  push_cast at he
  unfold gain
  push_cast
  linear_combination he / 4

def centered (l : ℤ) (f : ℤ → ℂ) (j : ℤ) : ℂ :=
  (2 * f j - f (j+l) - f (j-l)) / 4

def profile (s : Finset ι) (z : ι → ℂ) (w : ι → ℝ) (j : ℤ) : ℂ :=
  ∑ i ∈ s, (w i : ℂ) * z i ^ j

lemma centered_profile (s : Finset ι) (z : ι → ℂ) (w : ι → ℝ)
    (hz : ∀ i ∈ s, ‖z i‖ = 1) (l : ℤ) :
    centered l (profile s z w) =
      profile s z (fun i => w i * gain (z i ^ l)) := by
  funext j
  simp only [profile, centered, Finset.mul_sum, ← Finset.sum_sub_distrib,
    div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hn : z i ≠ 0 := norm_ne_zero_iff.mp (by rw [hz i hi]; norm_num)
  rw [Complex.ofReal_mul, gain_eq (show ‖z i ^ l‖ = 1 by rw [norm_zpow, hz i hi, one_zpow]),
    zpow_add₀ hn, sub_eq_add_neg j l, zpow_add₀ hn, zpow_neg]
  ring

lemma centered_iterate (s : Finset ι) (z : ι → ℂ) (w : ι → ℝ)
    (hz : ∀ i ∈ s, ‖z i‖ = 1) (l : ℤ) (r : ℕ) :
    (centered l)^[r] (profile s z w) =
      profile s z (fun i => w i * gain (z i ^ l) ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, centered_profile _ _ _ hz]
    simp only [pow_succ, mul_assoc]

/-- Short-arc samples of a filtered positive spectral sum control any one
of its weights, even when only an approximation to that sum is measured. -/
theorem weight_le (s : Finset ι) (z : ι → ℂ) (w : ι → ℝ)
    (hz : ∀ i ∈ s, ‖z i‖ = 1) (hw : ∀ i ∈ s, 0 ≤ w i)
    (l v : ℤ) (r a : ℕ) (f : ℤ → ℂ) {B ε : ℝ} (hb : 0 ≤ B) (hε : 0 ≤ ε)
    (hs : ∀ j < s.card, ‖f (v * ↑(a+j))‖ ≤ B)
    (he : ∀ j < s.card, ‖(centered l)^[r] (profile s z w) (v * ↑(a+j)) -
      f (v * ↑(a+j))‖ ≤ ε) {i : ι} (hi : i ∈ s) :
    w i * gain (z i ^ l) ^ r ≤ 3 ^ (a + s.card) * (ε+B) := by
  let c := fun j => w j * gain (z j ^ l) ^ r
  have hc : ∀ j ∈ s, 0 ≤ c j := by
    intro j hj
    have hu : ‖z j ^ l‖ = 1 := by rw [norm_zpow, hz j hj, one_zpow]
    exact mul_nonneg (hw j hj) (pow_nonneg (gain_mem hu).1 _)
  let p := fun j => z j ^ v
  have hp : ∀ j ∈ s, ‖p j‖ = 1 := by
    intro j hj
    simp [p, norm_zpow, hz j hj]
  have h : ∀ j < s.card, ‖wave s p (fun k => c k) (a+j)‖ ≤ ε+B := by
    intro j hj
    have hd := he j hj
    rw [centered_iterate _ _ _ hz] at hd
    simp only [profile, zpow_mul, zpow_natCast] at hd
    exact (norm_le_norm_sub_add _ _).trans (add_le_add hd (hs j hj))
  have hu := extrapolate s p (fun k => c k) hp a (add_nonneg hε hb) h
  simp only [wave, pow_zero, mul_one, ← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg hc)] at hu
  exact (Finset.single_le_sum hc hi).trans hu

end Mettapedia.Analysis.ExponentialSumSampling
