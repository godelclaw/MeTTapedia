import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mettapedia.Analysis.CircleDeterminant
import Mettapedia.Analysis.ExponentialLattice

/-!
# Uniform response of a flat charged channel

For a period carried by one link direction the charged Laplacian
is a sum of the transverse dispersion and a shifted circle symbol.
The transverse zero sector has its spatially constant label removed.
The estimate holds for every subset of the other transverse lines.
-/

set_option autoImplicit false
noncomputable section

open Finset Mettapedia.Analysis.CircleDeterminant Mettapedia.Analysis.ExponentialLattice

namespace Mettapedia.QuantumTheory.YangMills.WilsonPeriodDrift.Charged

abbrev Label := Fin 3 → ℤ

def principal (n : ℕ) (k : Label) := ∀ i, |(k i:ℝ)| ≤ (n:ℝ)/2

def angle (n : ℕ) (a : ℤ) := 2 * Real.pi * (a / (n:ℝ))

def dispersion (n : ℕ) (k : Label) := ∑ i, symbol (angle n (k i))

variable {n : ℕ} {k : Label}

lemma price_bound (n : ℕ) (k : Label) :
    0 ≤ dispersion n k ∧ dispersion n k ≤ 12 := by
  refine ⟨sum_nonneg fun _ _ => (symbol_bounds _).1, ?_⟩
  calc
    _ ≤ ∑ _ : Fin 3, (4:ℝ) := by
      apply sum_le_sum
      intro i _
      unfold symbol
      linarith [Real.neg_one_le_cos (angle n (k i))]
    _ = _ := by norm_num

lemma axis_bound (hn : 0 < n) (hk : principal n k) (i : Fin 3) :
    16 * (|(k i:ℝ)| / n)^2 ≤ dispersion n k := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hu : |(k i:ℝ)| / n ≤ 1/2 := by rw [div_le_iff₀ hn']; linarith [hk i]
  have hv : |angle n (k i)| ≤ Real.pi := by
    rw [angle, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
      abs_div, abs_of_pos hn']
    nlinarith [Real.pi_pos]
  apply le_trans _ (single_le_sum (f := fun j => symbol (angle n (k j)))
    (fun _ _ => (symbol_bounds _).1) (mem_univ i))
  have hl := Real.cos_le_one_sub_mul_cos_sq hv
  have he : 2 / Real.pi ^ 2 * angle n (k i) ^ 2 = 8 * (|(k i:ℝ)| / n)^2 := by
    rw [angle, mul_pow, mul_pow, div_pow, div_pow, sq_abs]
    field_simp
    ring
  rw [he] at hl
  unfold symbol
  linarith

lemma exists_factor (hn : 0 < n) (hk : principal n k) (hne : k ≠ 0) :
    ∃ r : ℝ, 1/16 ≤ r ∧ r < 1 ∧ r * dispersion n k = (1-r)^2 := by
  have hp : 0 < dispersion n k := by
    obtain ⟨i,hi⟩ : ∃ i, k i ≠ 0 := by
      by_contra! h
      exact hne (funext h)
    apply lt_of_lt_of_le _ (axis_bound hn hk i)
    have ha : (k i:ℝ) ≠ 0 := by exact_mod_cast hi
    positivity
  let f := fun r : ℝ => r * dispersion n k - (1-r)^2
  have hc : Continuous f := by unfold f; fun_prop
  have hl : f (1/16) ≤ 0 := by dsimp [f]; linarith [(price_bound n k).2]
  have hu : 0 < f 1 := by simpa [f]
  obtain ⟨r,⟨hr,hr'⟩,he⟩ := intermediate_value_Icc (show (1:ℝ)/16 ≤ 1 by norm_num)
    hc.continuousOn (show 0 ∈ Set.Icc (f (1/16)) (f 1) from ⟨hl,hu.le⟩)
  have he' : r ≠ 1 := by rintro rfl; exact hu.ne' he
  exact ⟨r,hr,lt_of_le_of_ne hr' he', sub_eq_zero.mp he⟩

lemma winding_decay (hn : 0 < n) (hk : principal n k) {r : ℝ}
    (hr : 1/16 ≤ r) (hu : r < 1) (hm : r * dispersion n k = (1-r)^2) :
    r^n ≤ Real.exp (-(1/3) * length k) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hi (i : Fin 3) : ((k i).natAbs:ℝ) ≤ n * (1-r) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, mul_comm, ← div_le_iff₀ hn']
    have hv := mul_le_mul hr (axis_bound hn hk i) (by positivity)
      (by linarith : 0 ≤ r)
    rw [hm] at hv
    exact le_of_sq_le_sq (by linarith) (by linarith)
  have hs : (length k:ℝ) ≤ 3 * n * (1-r) := by
    have hh := sum_le_sum (s := univ) (fun i _ => hi i)
    simp only [length, Nat.cast_sum]
    simpa [mul_assoc] using hh
  apply le_trans (pow_le_pow_left₀ (by linarith : 0 ≤ r)
    (show r ≤ Real.exp (r-1) by linarith [Real.add_one_le_exp (r-1)]) n)
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by linarith)

def cost (n : ℕ) (k : Label) (t : ℝ) :=
  Real.log (determinant n (dispersion n k) t / determinant n (dispersion n k) 0)

def decay := Real.exp (-(1/3))
def price := ((1 + decay) / (1 - decay)) ^ 3 / (1 - decay) ^ 2

lemma line_bound (hn : 0 < n) (hk : principal n k) (hne : k ≠ 0) (t : ℝ) :
    |cost n k t| ≤ Real.exp (-(1/3) * length k) * (t^2 / (1-decay)^2) := by
  obtain ⟨r, hr, hu, hm⟩ := exists_factor hn hk hne
  have hr' : 0 < r := by linarith
  have hp := winding_decay hn hk hr hu hm
  obtain ⟨h0,h1⟩ := log_winding hn hr' hu hm t
  have ha : 1 ≤ length k := by
    obtain ⟨i,hi⟩ : ∃ i, k i ≠ 0 := by
      by_contra! h
      exact hne (funext h)
    apply le_trans (b := (k i).natAbs)
    · omega
    · exact single_le_sum (f := fun j => (k j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have he : r^n ≤ decay := hp.trans (Real.exp_le_exp.mpr
    (by linarith [show (1:ℝ) ≤ length k by exact_mod_cast ha]))
  have hd : decay < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  rw [cost, abs_of_nonneg h0]
  apply h1.trans
  rw [← mul_div_assoc, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right
    (div_le_div₀ (Real.exp_pos _).le hp (sq_pos_of_pos (by linarith))
      (pow_le_pow_left₀ (by linarith) (by linarith) _)) (sq_nonneg _)

lemma charged_sum (hn : 0 < n) {S : Finset Label}
    (hS : ∀ k ∈ S, principal n k ∧ k ≠ 0) (t : ℝ) :
    ∑ k ∈ S, |cost n k t| ≤ price * t^2 := by
  apply (sum_le_sum (s := S) (fun k hk =>
    line_bound hn (hS k hk).1 (hS k hk).2 t)).trans
  rw [← sum_mul]
  have hs := (summable_length_kernel (show (0:ℝ)<1/3 by norm_num) 3).sum_le_tsum S
    (fun _ _ => (Real.exp_pos _).le)
  rw [tsum_length_kernel (by norm_num)] at hs
  apply (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ t^2 / (1-decay)^2)).trans
  unfold price decay
  exact le_of_eq (by ring)

/-- Difference of the charged log determinants, with the same zero label
omitted on both sides, including the other modes of its transverse line. -/
def channel (n : ℕ) (S : Finset Label) (t : ℝ) :=
  Real.log (reduced n t / reduced n 0) + ∑ k ∈ S, cost n k t

theorem channel_bound (hn : 0 < n) {S : Finset Label}
    (hS : ∀ k ∈ S, principal n k ∧ k ≠ 0) {t : ℝ} (ht : |t| ≤ 1/2) :
    |channel n S t| ≤ (2 + price) * t^2 := by
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (log_reduced hn ht)
    ((abs_sum_le_sum_abs _ _).trans (charged_sum hn hS t)))

def labels (n : ℕ) : Finset Label :=
  (Fintype.piFinset fun _ => Ico (-((n:ℤ)/2)) (n - (n:ℤ)/2)).erase 0

lemma mem_labels {k : Label} (hk : k ∈ labels n) : principal n k ∧ k ≠ 0 := by
  obtain ⟨hne,h⟩ := mem_erase.mp hk
  refine ⟨fun i => ?_,hne⟩
  have hh := mem_Ico.mp (Fintype.mem_piFinset.mp h i)
  have he : 2 * |k i| ≤ (n:ℤ) := by
    rcases abs_choice (k i) with h' | h' <;> omega
  have hu : 2 * |(k i:ℝ)| ≤ (n:ℝ) := by exact_mod_cast he
  linarith

/-- The neutral channel drops out. In quaternion period units the two
charged phases are twice the period with opposite signs. -/
def pair (n : ℕ) (u : ℝ) :=
  channel n (labels n) (2*u) + channel n (labels n) (-2*u)

theorem pair_bound (hn : 0 < n) {u : ℝ} (hu : |u| ≤ 1/4) :
    |pair n u| ≤ 8 * (2 + price) * u^2 := by
  have hp : |2 * u| ≤ 1/2 := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith
  have hm : |-2 * u| ≤ 1/2 := by rw [neg_mul, abs_neg]; exact hp
  have hs : ∀ k ∈ labels n, principal n k ∧ k ≠ 0 := fun _ h => mem_labels h
  apply (abs_add_le _ _).trans
  apply (add_le_add (channel_bound hn hs hp) (channel_bound hn hs hm)).trans
  exact le_of_eq (by ring)

end Mettapedia.QuantumTheory.YangMills.WilsonPeriodDrift.Charged
