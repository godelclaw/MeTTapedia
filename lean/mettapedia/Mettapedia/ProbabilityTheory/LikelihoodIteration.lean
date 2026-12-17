import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

/-!
# Multiplicative errors under successive conditional integrations

The output sigma-algebras may vary without nesting. The reference law is
fixed on a common history, so a change of weight is made before projecting
to each new observation. The norm exponent decreases by a prescribed
increment in its reciprocal.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory Finset
open scoped ENNReal

namespace Mettapedia.ProbabilityTheory.LikelihoodIteration

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma norm_one {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (1 : Ω → ℝ) p μ = 1 := by
  change eLpNorm (fun _ : Ω => (1 : ℝ)) p μ = 1
  rw [eLpNorm_const _ (zero_lt_one.trans_le hp).ne' (by exact NeZero.ne μ)]
  simp

omit [IsProbabilityMeasure μ] in
private lemma holder {D F : Ω → ℝ} {p q r : ℝ≥0∞} [p.HolderTriple q r]
    (hd : MemLp D p μ) (hf : MemLp F q μ) :
    eLpNorm (D * F) r μ ≤ eLpNorm D p μ * eLpNorm F q μ := by
  have ht := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := p) (q := q) (r := r) hd.1 hf.1
    (· * ·) 1 (.of_forall fun x => by simp [nnnorm_mul])
  rw [ENNReal.coe_one, one_mul] at ht
  exact ht

/-- One step, including the interaction between the old and new errors. -/
theorem step {D F : Ω → ℝ} {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {p q r : ℝ≥0∞} [p.HolderTriple q r] (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hd : MemLp D p μ) (hf : MemLp F q μ) :
    1 + eLpNorm (μ[D * F | m] - 1) r μ ≤
      (1 + eLpNorm (D - 1) p μ) * (1 + eLpNorm (F - 1) q μ) := by
  let : MeasurableSpace Ω := m₀
  have hc : MemLp (1 : Ω → ℝ) p μ := memLp_const _
  have hc' : MemLp (1 : Ω → ℝ) q μ := memLp_const _
  have he := condExp_sub ((hf.mul hd : MemLp (D * F) r μ).integrable hr)
    (hc.integrable hp) m
  rw [show μ[(1 : Ω → ℝ) | m] = 1 from condExp_const hm (1 : ℝ)] at he
  have hprod := holder (r := r) hd (hf.sub hc')
  have hid := holder (r := r) (hd.sub hc) hc'
  rw [mul_one, norm_one hq, mul_one] at hid
  have hD : eLpNorm D p μ ≤ 1 + eLpNorm (D - 1) p μ := by
    have h := eLpNorm_add_le hc.1 (hd.sub hc).1 hp
    rwa [norm_one hp, add_sub_cancel] at h
  have hdec : D * F - 1 = D * (F - 1) + (D - 1) := by ring
  have hsum : eLpNorm (D * F - 1) r μ ≤
      (1 + eLpNorm (D - 1) p μ) * eLpNorm (F - 1) q μ + eLpNorm (D - 1) p μ := by
    rw [hdec]
    refine (eLpNorm_add_le ((hf.sub hc').mul hd : MemLp _ r μ).1 (hd.sub hc).1 hr).trans ?_
    exact add_le_add (hprod.trans (mul_le_mul' hD le_rfl)) hid
  rw [← eLpNorm_congr_ae he]
  refine le_trans (add_le_add le_rfl ((eLpNorm_condExp_le_eLpNorm (m := m) (μ := μ) (D * F - 1) hr).trans hsum)) ?_
  apply le_of_eq
  ring

/-- No restriction that a later observation determine an earlier one. -/
def density (μ : Measure Ω) (m : ℕ → MeasurableSpace Ω) (F : ℕ → Ω → ℝ) :
    ℕ → Ω → ℝ
  | 0 => 1
  | i + 1 => μ[density μ m F i * F i | m i]

/-- The Hölder cost of each of the first i transitions is 1/q. -/
def exponent (q : ℝ≥0∞) (i : ℕ) := ((i : ℝ≥0∞) / q)⁻¹

lemma exponent_ge {q : ℝ≥0∞} {i : ℕ} (hi : (i : ℝ≥0∞) ≤ q) :
    1 ≤ exponent q i :=
  ENNReal.one_le_inv.mpr ((ENNReal.div_le_div_right hi q).trans ENNReal.div_self_le_one)

lemma exponent_step (q : ℝ≥0∞) (i : ℕ) :
    (exponent q i).HolderTriple q (exponent q (i+1)) := by
  constructor
  simp only [exponent, inv_inv, Nat.cast_add, Nat.cast_one, ENNReal.add_div, one_div]

/-- Every factor can include a cutoff. No lower bound on the resulting
densities is needed for this estimate. -/
theorem iterate (m : ℕ → MeasurableSpace Ω) (F : ℕ → Ω → ℝ)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (n : ℕ) (hn : (n : ℝ≥0∞) ≤ q)
    (hm : ∀ i < n, m i ≤ m₀) (hF : ∀ i < n, MemLp (F i) q μ) :
    MemLp (density μ m F n) (exponent q n) μ ∧
    1 + eLpNorm (density μ m F n - 1) (exponent q n) μ ≤
      ∏ i ∈ range n, (1 + eLpNorm (F i - 1) q μ) := by
  induction n with
  | zero =>
    rw [density]
    exact ⟨memLp_const _, by simp⟩
  | succ n ih =>
    have hn' : (n : ℝ≥0∞) ≤ q := le_trans (by exact_mod_cast n.le_succ) hn
    obtain ⟨hd, h⟩ := ih hn' (fun i hi => hm i (Nat.lt_succ_of_lt hi))
      (fun i hi => hF i (Nat.lt_succ_of_lt hi))
    have := exponent_step q n
    have hf := hF n n.lt_succ_self
    rw [density, prod_range_succ]
    refine ⟨MemLp.condExp (exponent_ge hn) (hf.mul hd), ?_⟩
    exact (step (hm n n.lt_succ_self) (exponent_ge hn') hq (exponent_ge hn) hd hf).trans
      (mul_le_mul' h le_rfl)

/-- For q at least the number of steps, the same exponential majorant
bounds every prefix in its own output norm. -/
theorem prefix_bound (m : ℕ → MeasurableSpace Ω) (F : ℕ → Ω → ℝ)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {n : ℕ} (hn : (n : ℝ≥0∞) ≤ q)
    (hm : ∀ i < n, m i ≤ m₀) (hF : ∀ i < n, MemLp (F i) q μ)
    (ε : ℕ → ℝ) (hε : ∀ i, 0 ≤ ε i)
    (he : ∀ i < n, lpNorm (F i - 1) q μ ≤ ε i) {k : ℕ} (hk : k ≤ n) :
    lpNorm (density μ m F k - 1) (exponent q k) μ ≤
      Real.exp (∑ i ∈ range n, ε i) - 1 := by
  obtain ⟨hd,h⟩ := iterate m F hq k (le_trans (by exact_mod_cast hk) hn)
    (fun i hi => hm i (hi.trans_le hk)) (fun i hi => hF i (hi.trans_le hk))
  have hs : (∏ i ∈ range k, (1 + eLpNorm (F i - 1) q μ)) ≤
      ∏ i ∈ range k, ENNReal.ofReal (1 + ε i) := by
    refine prod_le_prod' fun i hi => ?_
    have hi' := (mem_range.mp hi).trans_le hk
    have hf := (hF i hi').sub (show MemLp (1 : Ω → ℝ) q μ from memLp_const _)
    rw [ENNReal.ofReal_add zero_le_one (hε i), ENNReal.ofReal_one, ← ofReal_lpNorm hf]
    exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (he i hi'))
  have hsub := hd.sub (show MemLp (1 : Ω → ℝ) (exponent q k) μ from memLp_const _)
  have he' : (∏ i ∈ range k, ENNReal.ofReal (1 + ε i)) ≤
      ENNReal.ofReal (Real.exp (∑ i ∈ range n, ε i)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => add_nonneg zero_le_one (hε i))]
    exact ENNReal.ofReal_le_ofReal ((Real.prod_one_add_le_exp_sum _ hε).trans
      (Real.exp_le_exp.mpr (sum_le_sum_of_subset_of_nonneg (range_mono hk)
        (fun i _ _ => hε i))))
  have ht := h.trans (hs.trans he')
  rw [← ofReal_lpNorm hsub, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one lpNorm_nonneg,
    ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at ht
  exact le_sub_iff_add_le'.mpr ht

end Mettapedia.ProbabilityTheory.LikelihoodIteration
