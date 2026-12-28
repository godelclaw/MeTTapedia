import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Detecting many eigenvalues near a positive rate from real power sums

The spectrum can be complex. Multiplying by powers of one plus the
spectral variable suppresses phases away from zero. The order of the
test polynomial is chosen before the asymptotic parameter. We use an
asymptotic radius bound, a square sum bound and fixed trace powers.
-/

set_option autoImplicit false
noncomputable section

open Filter Finset

namespace Mettapedia.Analysis.SpectrumCluster

variable {ι : Type*}

private def test (z : ℂ) (j n : ℕ) : ℝ := (z^(j+4) * (z+1)^n).re

private theorem test_le (z : ℂ) (j n : ℕ) :
    |test z j n| ≤ ‖z‖^2 * ‖z‖^(j+2) * ‖z+1‖^n := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_pow,norm_pow,← pow_add,show 2+(j+2) = j+4 by omega]

private theorem test_sum {z : ι → ℂ} (hb : ∀ i, ‖z i‖ ≤ 2)
    (hs : Summable fun i => ‖z i‖^2) (j n : ℕ) :
    Summable fun i => test (z i) j n := by
  have hh (i : ι) : ‖z i+1‖ ≤ 3 := by
    linarith [norm_add_le (z i) 1, norm_one (α := ℂ),hb i]
  exact summable_abs_iff.mp (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (by
    intro i
    refine (test_le _ _ _).trans ?_
    rw [mul_assoc]
    gcongr
    · exact hb _
    · exact hh _) (hs.mul_right ((2:ℝ)^(j+2) * 3^n)))

private theorem advance {z : ι → ℂ} (hb : ∀ i, ‖z i‖ ≤ 2)
    (hs : Summable fun i => ‖z i‖^2) (j n : ℕ) :
    ∑' i, test (z i) j (n+1) =
      (∑' i, test (z i) (j+1) n) + ∑' i, test (z i) j n := by
  rw [← (test_sum hb hs (j+1) n).tsum_add (test_sum hb hs j n)]
  refine tsum_congr fun i => ?_
  unfold test
  rw [← Complex.add_re]
  congr 1
  ring

private theorem phase {z : ℂ} {e t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (he : 16*t = e^2) (he₀ : 0 < e) (hb : ‖z‖ ≤ 1+t) (h : e ≤ ‖z-1‖) :
    ‖z+1‖ ≤ 2-t := by
  have ha : ‖z+1‖^2 + ‖z-1‖^2 = 2*‖z‖^2+2 := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.sq_norm,Complex.normSq_add,Complex.normSq_sub,
      Complex.normSq_one]
    ring
  nlinarith [sq_le_sq₀ (norm_nonneg z) (by linarith : 0 ≤ 1+t) |>.mpr hb,
    pow_le_pow_left₀ he₀.le h 2,norm_nonneg (z+1)]

private theorem finite_disk {z : ι → ℂ} {e : ℝ} (he : e < 1)
    (hs : Summable fun i => ‖z i‖^2) :
    ∃ S : Finset ι, (∀ i, i ∈ S ↔ ‖z i - 1‖ < e) ∧
        S.card * (1-e)^2 ≤ ∑' i, ‖z i‖^2 := by
  have ha (i : ι) (hi : ‖z i-1‖ < e) : (1-e)^2 ≤ ‖z i‖^2 := by
    refine pow_le_pow_left₀ (by linarith) ?_ _
    have ht := norm_sub_le (z i) (z i - 1)
    rw [sub_sub_cancel,norm_one] at ht
    linarith
  have hh := eventually_cofinite.mp (hs.tendsto_cofinite_zero.eventually
    (gt_mem_nhds (show (0:ℝ) < (1-e)^2 by exact sq_pos_of_pos (by linarith))))
  have hf : {i | ‖z i - 1‖ < e}.Finite :=
    hh.subset fun i hi => not_lt.mpr (ha i hi)
  refine ⟨hf.toFinset,fun i => hf.mem_toFinset,?_⟩
  refine le_trans ?_ (hs.sum_le_tsum hf.toFinset (fun _ _ => sq_nonneg _))
  simpa only [sum_const,nsmul_eq_mul] using
    sum_le_sum (s := hf.toFinset) (fun i hi => ha i (hf.mem_toFinset.mp hi))

private theorem estimate {z : ι → ℂ} {e t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (he : 16*t = e^2) (he₀ : 0 < e) (hb : ∀ i, ‖z i‖ ≤ 1+t)
    (hs : Summable fun i => ‖z i‖^2) {S : Finset ι} (hS : ∀ i, i ∈ S ↔ ‖z i - 1‖ < e)
    (n : ℕ) :
    ∑' i, test (z i) 0 n ≤ (16*3^n) * S.card + 4*(2-t)^n * ∑' i, ‖z i‖^2 := by
  classical
  have ha (i : ι) : ‖z i‖ ≤ 2 := by linarith [hb i]
  have hi : HasSum (fun i => if i ∈ S then 16*(3:ℝ)^n else 0)
      (16*3^n * S.card) := by
    have hh : HasSum (fun i => if i ∈ S then 16*(3:ℝ)^n else 0)
        (∑ i ∈ S, if i ∈ S then 16*3^n else 0) :=
      hasSum_sum_of_ne_finset_zero fun i h => ite_eq_right h
    simpa [sum_ite_mem,mul_comm (S.card:ℝ)] using hh
  have hu := hi.add (hs.hasSum.mul_left (4*(2-t)^n))
  rw [← hu.tsum_eq]
  refine (test_sum ha hs 0 n).tsum_le_tsum ?_ hu.summable
  intro i
  have ht'' : 0 ≤ 2-t := by linarith
  refine le_trans ((le_abs_self _).trans (test_le _ _ _)) ?_
  by_cases h : i ∈ S
  · rw [ite_eq_left h]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have hr : ‖z i + 1‖ ≤ 3 := by
      linarith [ha i,norm_add_le (z i) 1,norm_one (α := ℂ)]
    have hd : ‖z i‖^2 * ‖z i‖^(0+2) ≤ 16 := by
      norm_num
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) (ha i) 4]
    exact mul_le_mul hd (pow_le_pow_left₀ (norm_nonneg _) hr _) (by positivity) (by norm_num)
  rw [ite_eq_right h,zero_add (M := ℝ),mul_comm (4*(2-t)^n) (‖z i‖^2),mul_assoc]
  have hr := phase ht ht' he he₀ (hb i) (not_lt.mp (mt (hS i).mpr h))
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (by nlinarith [ha i,norm_nonneg (z i)] : ‖z i‖^2 ≤ 4) (pow_le_pow_left₀ (norm_nonneg _) hr _)
    (by positivity) (by norm_num)) (sq_nonneg _)

/-- For every fixed disk about the positive leading rate, the number of
entries in the disk is comparable to the weight. Entries are normalized
by that rate. The lower bound on power sums has a common prefactor, but
its onset can depend on the (fixed) power. -/
theorem cluster {α : Type*} {l : Filter α} {z : α → ι → ℂ} {W : α → ℝ} {M : ℝ}
    (hM : 0 < M) (hw : ∀ᶠ t in l, 0 < W t)
    (hhs : ∀ᶠ t in l, (Summable fun i => ‖z t i‖^2) ∧ ∑' i, ‖z t i‖^2 ≤ M * W t)
    (hr : ∀ δ : ℝ, 0 < δ → ∀ᶠ t in l, ∀ i, ‖z t i‖ ≤ 1+δ)
    (hp : ∀ u : ℝ, 0 < u → u < 1 → ∃ c : ℝ, 0 < c ∧
        ∀ j : ℕ, ∀ᶠ t in l, c * W t * u^j ≤ ∑' i, (z t i ^ (j+4)).re)
    {e : ℝ} (he : 0 < e) (he' : e < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ t in l, ∃ S : Finset ι,
      (∀ i, i ∈ S ↔ ‖z t i - 1‖ < e) ∧ c * W t ≤ (S.card:ℝ) ∧ (S.card:ℝ) ≤ C * W t := by
  let a := e^2/16
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 1 := by unfold a; nlinarith
  let u := 1-a/2
  have hu : 0 < u := by unfold u; linarith
  obtain ⟨c,hc,hl⟩ := hp u hu (by unfold u; linarith)
  have hpoly (n j : ℕ) : ∀ᶠ t in l,
      c * W t * u^j * (1+u)^n ≤ ∑' i, test (z t i) j n := by
    induction n generalizing j with
    | zero => simpa [test] using hl j
    | succ n ih =>
      filter_upwards [ih j,ih (j+1), hr a ha, hhs] with t hj hj' hb hs
      rw [advance (fun i => (hb i).trans (by linarith)) hs.1,pow_succ]
      rw [pow_succ] at hj'
      linarith
  have hratio : (2-a)/(1+u) < 1 := by
    rw [div_lt_one (by positivity)]
    unfold u
    linarith
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by exact div_nonneg (by linarith) (by positivity)) hratio).eventually
      (gt_mem_nhds (show (0:ℝ) < (c/2)/(4*M) by positivity))).exists
  rw [div_pow,div_lt_div_iff₀ (by positivity) (by positivity)] at hn
  have he₁ : 0 < 1-e := by linarith
  refine ⟨(c/2)*(1+u)^n/(16*3^n), M/(1-e)^2, by positivity, by positivity, ?_⟩
  filter_upwards [hpoly n 0, hr a ha, hhs, hw] with t ht hb hs ht'
  obtain ⟨S,hS,hS'⟩ := finite_disk he' hs.1
  refine ⟨S,hS,?_,?_⟩
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have hb' := estimate ha.le ha'.le (by unfold a; ring) he hb hs.1 hS n
    have hh := mul_le_mul_of_nonneg_left hs.2
      (show (0:ℝ) ≤ 4*(2-a)^n from mul_nonneg (by norm_num) (pow_nonneg (by linarith) _))
    rw [pow_zero,mul_one] at ht
    linarith [mul_le_mul_of_nonneg_right hn.le ht'.le]
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact hS'.trans hs.2

end Mettapedia.Analysis.SpectrumCluster
