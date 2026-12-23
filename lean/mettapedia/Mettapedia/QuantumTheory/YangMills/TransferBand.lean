import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.LinearCombination

/-!
# Detecting an isolated band by moments of positive transfer weights

Take three traces near a common integer, at times one, two and four.
The transfer weights need no normalization by a leading eigenvalue.
A fourth degree nonnegative polynomial separates weights near zero
from those near one. Extrapolation cancelling three variations of
the latter gives a quadratic error, including for non-simple bands.
-/

set_option autoImplicit false
noncomputable section
open Real Filter

namespace Mettapedia.QuantumTheory.YangMills.TransferDefect.Band

variable {ι : Type*}

def cost (w : ℝ) := w * (2+w) * (w-1)^2

def mark (w : ℝ) := if 1/2 ≤ w then (1:ℝ) else 0

def upper (w : ι → ℝ) : Set ι := {i | 1/2 ≤ w i}

lemma cost_nonneg {w : ℝ} (h : 0 ≤ w) : 0 ≤ cost w := by unfold cost; positivity

theorem upper_finite {w : ι → ℝ} (h : Summable w) : (upper w).Finite := by
  have hh := h.tendsto_cofinite_zero.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
  exact (eventually_cofinite.mp hh).subset fun _ hj => not_lt.mpr hj

theorem marks_sum {w : ι → ℝ} (h : Summable w) :
    HasSum (fun i => mark (w i)) ((upper w).ncard : ℝ) := by
  classical
  have hf := upper_finite h
  have a : ∑ i ∈ hf.toFinset, mark (w i) = ((upper w).ncard : ℝ) := by
    rw [Finset.sum_congr (s₂ := hf.toFinset) (g := fun _ => (1:ℝ)) rfl (by
      intro i hi
      exact ite_eq_left (hf.mem_toFinset.mp hi))]
    simp [Set.ncard_eq_toFinset_card _ hf]
  rw [← a]
  exact hasSum_sum_of_ne_finset_zero (by
    intro i hi
    exact ite_eq_right (by rwa [hf.mem_toFinset] at hi))

private lemma abs_sum_le {f g : ι → ℝ} {a b : ℝ} (hf : HasSum f a) (hg : HasSum g b)
    (h : ∀ i, |f i| ≤ g i) : |a| ≤ b := by
  exact abs_le'.2 ⟨hasSum_le (fun i => (le_abs_self _).trans (h i)) hf hg,
    hasSum_le (fun i => (neg_le_abs _).trans (h i)) hf.neg hg⟩

lemma high {w : ℝ} (h : 1/2 ≤ w) : (w-1)^2 ≤ cost w ∧ (w^2-1)^2 ≤ 2*cost w := by
  have h1 : 1 ≤ w*(2+w) := by nlinarith
  unfold cost
  constructor
  · exact le_mul_of_one_le_left (sq_nonneg _) h1
  · nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg (w-1))]

lemma low {w : ℝ} (hw : 0 ≤ w) (h : w < 1/2) : w ≤ 2 * cost w := by
  unfold cost
  have h1 : 1 ≤ 2 * (2+w) * (w-1)^2 := by
    have hu : 1/4 ≤ (w-1)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hu hw]
  linarith only [mul_le_mul_of_nonneg_left h1 hw]

lemma round {w : ℝ} (hw : 0 ≤ w) : |2*w-w^2 - mark w| ≤ 4 * cost w := by
  have h0 := cost_nonneg hw
  unfold mark
  split_ifs with h
  · exact abs_le.mpr (by constructor <;> nlinarith [(high h).1])
  · have hh := low hw (lt_of_not_ge h)
    exact abs_le.mpr (by constructor <;> nlinarith)

lemma moment_cost {w : ι → ℝ} {a b c : ℝ}
    (h₁ : HasSum w a) (h₂ : HasSum (fun i => w i ^ 2) b)
    (h₄ : HasSum (fun i => w i ^ 4) c) :
    HasSum (fun i => cost (w i)) (2*a - 3*b + c) := by
  refine (((h₁.mul_left 2).sub (h₂.mul_left 3)).add h₄).congr_fun ?_
  intro i
  unfold cost
  ring

variable {w : ι → ℝ} {Z : ℕ → ℝ} {N : ℕ} {δ : ℝ}

/-- The size of the band is recovered from the traces at three times. -/
theorem rank (hw : ∀ i, 0 ≤ w i) (hδ : δ ≤ 1/100)
    (hz : ∀ n : ℕ, 0 < n → HasSum (fun i => w i ^ n) (Z n))
    (h₁ : |Z 1 - N| ≤ δ) (h₂ : |Z 2 - N| ≤ δ) (h₄ : |Z 4 - N| ≤ δ) :
    (upper w).ncard = N ∧ ∀ i, cost (w i) ≤ 6*δ := by
  have ha : HasSum w (Z 1) := by simpa using hz 1 (by decide)
  have hb := hz 2 (by decide)
  have hc := hz 4 (by decide)
  have hd := moment_cost ha hb hc
  have hd' : 2*Z 1 - 3*Z 2 + Z 4 ≤ 6*δ := by
    linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₄]
  have hr := abs_sum_le (((ha.mul_left 2).sub hb).sub (marks_sum ha.summable))
    (hd.mul_left 4) (fun i => round (hw i))
  have hr' : |((upper w).ncard : ℝ) - N| < 1 := by
    rw [abs_lt]
    constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp hr,hd',hδ]
  constructor
  · have hh : (upper w).ncard < N + 1 ∧ N < (upper w).ncard + 1 := by
      exact_mod_cast (show ((upper w).ncard : ℝ) < N + 1 ∧ (N:ℝ) < (upper w).ncard + 1 from
        by constructor <;> linarith only [abs_lt.mp hr'])
    omega
  · intro i
    exact le_trans ((hd.summable.le_tsum i (fun j _ => cost_nonneg (hw j))).trans_eq
      hd.tsum_eq) hd'


private lemma sq_le_two {u : ℝ} (h0 : 0 ≤ u) (h : cost u ≤ 6*(1/100)) : u^2 ≤ 2 := by
  by_cases hu : 1/2 ≤ u
  · nlinarith only [h, (high hu).2, sq_nonneg (u^2-2)]
  · nlinarith

private lemma advance_point {u : ℝ} (hu : 0 ≤ u) (h : u^2 ≤ 2) :
    |(u^8 - mark u) - 4 * (u^2 - mark u)| ≤ 22 * cost u := by
  unfold mark
  split_ifs with h'
  · have hb : (u^2)^2 + 2*u^2 + 3 ≤ 11 := by nlinarith
    have he : u^8 - 1 - 4*(u^2-1) = ((u^2)^2+2*u^2+3) * (u^2-1)^2 := by ring
    rw [he, abs_of_nonneg (by positivity)]
    exact (mul_le_mul hb (high h').2 (sq_nonneg _) (by norm_num)).trans_eq (by ring)
  · have hf := lt_of_not_ge h'
    have hh : u^8 ≤ u^2 := pow_le_pow_of_le_one hu (by linarith) (by decide)
    rw [abs_le]
    constructor <;> nlinarith [low hu hf,pow_nonneg hu 8]

theorem advance (hw : ∀ i, 0 ≤ w i) (hδ : δ ≤ 1/100)
    (hz : ∀ n : ℕ, 0 < n → HasSum (fun i => w i ^ n) (Z n))
    (h₁ : |Z 1 - N| ≤ δ) (h₂ : |Z 2 - N| ≤ δ) (h₄ : |Z 4 - N| ≤ δ) :
    |Z 8 - N| ≤ 136 * δ := by
  obtain ⟨hr, hc⟩ := rank hw hδ hz h₁ h₂ h₄
  have ha : HasSum w (Z 1) := by simpa using hz 1 (by decide)
  have hm := marks_sum ha.summable
  rw [hr] at hm
  have hd := moment_cost ha (hz 2 (by decide)) (hz 4 (by decide))
  have hh := abs_sum_le (((hz 8 (by decide)).sub hm).sub (((hz 2 (by decide)).sub hm).mul_left 4))
    (hd.mul_left 22) (fun i => advance_point (hw i) (sq_le_two (hw i)
      ((hc i).trans (by linarith))))
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₄,abs_le.mp hh]

private def poly (u : ℝ) :=
  u^12 + 4*u^11 + 10*u^10 + 20*u^9 + 35*u^8 + 56*u^7 + 84*u^6 +
  120*u^5 + 155*u^4 + 180*u^3 + 186*u^2 + 164*u + 105

private lemma poly_le {u : ℝ} (hu : 0 ≤ u) (h : u ≤ 2) : poly u ≤ 65536 := by
  have h' : poly u ≤ poly 2 := by
    unfold poly
    gcongr
  exact h'.trans (by norm_num [poly])

def err (u b : ℝ) :=
  256*(u-b) - 160*(u^2-b) + 10*(u^8-b) - (u^16-b)

private lemma err_one (u : ℝ) :
    err u 1 = -poly u * ((u-1)^2)^2 := by
  unfold err poly
  ring

private lemma error_point {u : ℝ} (hu : 0 ≤ u) (h : u^2 ≤ 2) :
    |err (u^2) (mark u)| ≤ 262144 * (cost u)^2 := by
  unfold mark
  split_ifs with hh
  · have hp : 0 ≤ poly (u^2) := by unfold poly; positivity
    rw [err_one, abs_mul, abs_neg, abs_of_nonneg hp, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul (poly_le (sq_nonneg _) h)
      (pow_le_pow_left₀ (sq_nonneg _) (high hh).2 2) (sq_nonneg _) (by norm_num)).trans_eq
        (by ring)
  · have hs := low hu (lt_of_not_ge hh)
    have h0 := sq_nonneg u
    have h1 : u^2 ≤ 1 := by nlinarith
    have hb (n : ℕ) (hn : 1 ≤ n) : (u^2)^n ≤ u^2 :=
      (pow_le_pow_of_le_one h0 h1 hn).trans_eq (pow_one _)
    have he : |err (u^2) 0| ≤ 427 * u^2 := by
      unfold err
      rw [abs_le]
      constructor <;> linarith only [h0,
        pow_nonneg h0 2,pow_nonneg h0 8,pow_nonneg h0 16,
        hb 2 (by decide),hb 8 (by decide),hb 16 (by decide)]
    exact he.trans (by nlinarith [pow_le_pow_left₀ hu hs 2])


/-- The measured time is two. On the right the linear estimate uses
only times four, sixteen and thirty-two. The shorter measurements
enter in a quadratic error term independent of the multiplicity. -/
theorem backward (hw : ∀ i, 0 ≤ w i) (hδ : δ ≤ 1/100)
    (hz : ∀ n : ℕ, 0 < n → HasSum (fun i => w i ^ n) (Z n))
    (h₁ : |Z 1 - N| ≤ δ) (h₂ : |Z 2 - N| ≤ δ) (h₄ : |Z 4 - N| ≤ δ)
    {ε : ℝ} (ha : |Z 4 - N| ≤ ε) (hb : |Z 16 - N| ≤ ε) (hc : |Z 32 - N| ≤ ε) :
    |Z 2 - N| ≤ (171/256)*ε + 36864*δ^2 := by
  obtain ⟨hr, hd⟩ := rank hw hδ hz h₁ h₂ h₄
  have ht : HasSum w (Z 1) := by simpa using hz 1 (by decide)
  have hm := marks_sum ht.summable
  rw [hr] at hm
  have hk := moment_cost ht (hz 2 (by decide)) (hz 4 (by decide))
  have he := ((((hz 2 (by decide)).sub hm).mul_left 256).sub
    (((hz 4 (by decide)).sub hm).mul_left 160)).add
      (((hz 16 (by decide)).sub hm).mul_left 10)
  have hh := abs_sum_le (he.sub ((hz 32 (by decide)).sub hm))
    (hk.mul_left (262144*(6*δ))) (by
      intro i
      have h := error_point (hw i) (sq_le_two (hw i) ((hd i).trans (by linarith)))
      simp only [err, ← pow_mul] at h
      refine h.trans ?_
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hd i) (by norm_num)) (cost_nonneg (hw i)))
  have he' : 2*Z 1 - 3*Z 2 + Z 4 ≤ 6*δ := by
    linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₄]
  have he'' := hh.trans (mul_le_mul_of_nonneg_left he' (by
    have := (abs_nonneg _).trans h₁
    positivity))
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp ha,abs_le.mp hb,abs_le.mp hc,abs_le.mp he'']

end Mettapedia.QuantumTheory.YangMills.TransferDefect.Band
