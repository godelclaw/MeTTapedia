import Mettapedia.Analysis.PositiveContinuation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Positive continuation in the rapidity variable

For energy e and axial momentum p in the sector p ≥ e ≥ 0, write the
boosted heat term in the coordinate u = 1 − exp(−ξ). The Taylor series
in u has nonnegative coefficients. A local heat bound and a holomorphic
continuation of this sector's sum along the real segment therefore give
a finite number of states with e ≤ v p for the resulting speed v.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Complex
open scoped ComplexOrder Topology

namespace Mettapedia.QuantumTheory.YangMills.ThermalRapidity

private def pole (z : ℂ) : ℂ := (1 - z)⁻¹

/-- The Boltzmann weight after the change of rapidity coordinate. -/
def term (x e p : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (↑(-x * e) + ↑(x * (e+p)/2) * z + ↑(x * (p-e)/2) * (pole z - 1))

private theorem pole_analytic {z : ℂ} (hz : 1 - z ≠ 0) : AnalyticAt ℂ pole z :=
  (analyticAt_const.sub analyticAt_id).inv hz

theorem term_analytic {z : ℂ} (hz : 1 - z ≠ 0) (x e p : ℝ) : AnalyticAt ℂ (term x e p) z :=
  (analyticAt_const.add (analyticAt_const.mul analyticAt_id) |>.add
    (analyticAt_const.mul ((pole_analytic hz).sub analyticAt_const))).cexp

private theorem pole_deriv {z : ℂ} (hz : 1 - z ≠ 0) :
    HasDerivAt pole (pole z * pole z) z := by
  have hh := ((hasDerivAt_id' z).const_sub (1 : ℂ)).inv hz
  simpa only [pole, Pi.inv_def, neg_neg, one_div, sq, mul_inv] using! hh

private theorem mul_jet {f g : ℂ → ℂ} (ha : AnalyticAt ℂ f 0) (hb : AnalyticAt ℂ g 0)
    (n : ℕ) (hf : ∀ i ≤ n, 0 ≤ iteratedDeriv i f 0) (hg : ∀ i ≤ n, 0 ≤ iteratedDeriv i g 0) :
    0 ≤ iteratedDeriv n (f * g) 0 := by
  rw [iteratedDeriv_mul ha.contDiffAt hb.contDiffAt]
  exact Finset.sum_nonneg fun i hi => mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (hf i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))
    (hg _ (Nat.sub_le n i))

private theorem pole_jet (n : ℕ) : 0 ≤ iteratedDeriv n pole 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [pole]
    | succ k =>
      have he : deriv pole =ᶠ[𝓝 0] pole * pole := by
        filter_upwards [eventually_ne_nhds (show (0 : ℂ) ≠ 1 by simp)] with z hz
        exact (pole_deriv (sub_ne_zero.mpr hz.symm)).deriv
      have ha := pole_analytic (z := 0) (by simp)
      rw [iteratedDeriv_succ', he.iteratedDeriv_eq]
      exact mul_jet ha ha k (fun i hi => ih i (by omega)) fun i hi => ih i (by omega)

private def rate (a b : ℝ) (z : ℂ) := (a : ℂ) + (b : ℂ) * (pole z * pole z)

private theorem pole_zero : AnalyticAt ℂ pole 0 := pole_analytic (by simp)

private theorem rate_analytic (a b : ℝ) : AnalyticAt ℂ (rate a b) 0 :=
  analyticAt_const.add (analyticAt_const.mul (pole_zero.mul pole_zero))

private theorem rate_jet {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    0 ≤ iteratedDeriv n (rate a b) 0 := by
  have hd := pole_zero.mul pole_zero
  have hh : AnalyticAt ℂ (fun z => (b : ℂ) * (pole * pole) z) 0 := analyticAt_const.mul hd
  change 0 ≤ iteratedDeriv n ((fun _ : ℂ => (a : ℂ)) +
    (fun z => (b : ℂ) * (pole * pole) z)) 0
  rw [iteratedDeriv_add (analyticAt_const.contDiffAt) hh.contDiffAt,
    iteratedDeriv_const_mul _ hd.contDiffAt, iteratedDeriv_const]
  apply add_nonneg
  · split
    · exact_mod_cast ha
    · exact le_rfl
  · exact mul_nonneg (by exact_mod_cast hb) (mul_jet pole_zero pole_zero n
      (fun i _ => pole_jet i) (fun i _ => pole_jet i))

theorem term_jet {x e p : ℝ} (hx : 0 < x) (he : 0 ≤ e) (hp : e ≤ p) (n : ℕ) :
    0 ≤ iteratedDeriv n (term x e p) 0 := by
  let a := x * (e+p)/2
  let b := x * (p-e)/2
  have ha : 0 ≤ a := by unfold a; exact div_nonneg (mul_nonneg hx.le (by linarith)) (by norm_num)
  have hb : 0 ≤ b := by unfold b; exact div_nonneg (mul_nonneg hx.le (by linarith)) (by norm_num)
  have hd : deriv (term x e p) =ᶠ[𝓝 0] term x e p * rate a b := by
    filter_upwards [eventually_ne_nhds (show (0 : ℂ) ≠ 1 by simp)] with z hz
    have hh := ((((hasDerivAt_id' z).const_mul (a : ℂ)).const_add (↑(-x * e) : ℂ)).add
      (((pole_deriv (sub_ne_zero.mpr hz.symm)).sub_const 1).const_mul (b : ℂ))).cexp
    simpa only [mul_one] using! hh.deriv
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simp only [iteratedDeriv_zero, term, pole, sub_zero, inv_one, sub_self, mul_zero,
        add_zero, ← Complex.ofReal_exp]
      exact_mod_cast (Real.exp_pos _).le
    | succ n =>
      rw [iteratedDeriv_succ', hd.iteratedDeriv_eq]
      exact mul_jet (term_analytic (by simp) _ _ _) (rate_analytic _ _) n
        (fun i hi => ih i (by omega)) (fun i _ => rate_jet ha hb i)

private theorem local_bound {x e p c : ℝ} (he : 0 ≤ e) (hp : e ≤ p)
    {z : ℂ} (ha : x * z.re < c) (hb : x * (pole z - 1).re < c) :
    ‖term x e p z‖ ≤ Real.exp (-x * e + c * p) := by
  rw [term, Complex.norm_exp, Real.exp_le_exp]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  linarith [mul_le_mul_of_nonneg_right ha.le (show 0 ≤ e+p by linarith),
    mul_le_mul_of_nonneg_right hb.le (sub_nonneg.mpr hp)]

variable {ι : Type*} {x c u : ℝ} {e p : ι → ℝ} {F : ℂ → ℂ}

/-- A local exponential moment and continuation of the germ of the full
sector suffice. No bound on a sum at nonzero real rapidity is required. -/
theorem summable_term (hx : 0 < x) (he : ∀ i, 0 ≤ e i) (hp : ∀ i, e i ≤ p i)
    (hc : 0 < c) (hw : Summable fun i => Real.exp (-x * e i + c * p i))
    (hu : 0 ≤ u) (hu' : u < 1) (ha : ∀ v ∈ Icc 0 u, AnalyticAt ℂ F v)
    (hs : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun i => term x (e i) (p i) z) (F z)) :
    Summable fun i => ‖term x (e i) (p i) u‖ := by
  have he₁ : ∀ᶠ z in 𝓝 (0 : ℂ), x * z.re < c :=
    (continuous_re.continuousAt.const_mul x).eventually (gt_mem_nhds (by simpa using hc))
  have he₂ : ∀ᶠ z in 𝓝 (0 : ℂ), x * (pole z - 1).re < c := by
    have H := (continuous_re.continuousAt.comp (pole_zero.continuousAt.sub_const 1)).const_mul x
    exact H.eventually (gt_mem_nhds (by simpa [pole] using hc))
  have he₃ := eventually_ne_nhds (show (0 : ℂ) ≠ 1 by simp)
  obtain ⟨U, hU, ho, h0⟩ := mem_nhds_iff.mp (((he₁.and he₂).and he₃).and hs)
  refine Mettapedia.Analysis.PositiveContinuation.summable_norm hu ha
    (fun i v hv => term_analytic ?_ x (e i) (p i)) (fun i => term_jet hx (he i) (hp i))
    ho h0 (fun i z hz => term_analytic (sub_ne_zero.mpr (hU hz).1.2.symm) _ _ _)
    hw (fun i z hz => local_bound (he i) (hp i) (hU hz).1.1.1 (hU hz).1.1.2)
    (fun z hz => (hU hz).2)
  exact sub_ne_zero.mpr (by exact_mod_cast (hv.2.trans_lt hu').ne')

/-- Exact change of variable, with r = exp(−ξ) and u = 1 − r. -/
theorem norm_term (x e p : ℝ) (hu : u < 1) :
    ‖term x e p u‖ = Real.exp (x / 2 * ((p-e)/(1-u) - (p+e)*(1-u))) := by
  have h : 1 - u ≠ 0 := (sub_pos.mpr hu).ne'
  simp only [term, Complex.norm_exp, pole, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_inv, ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_re]
  congr 1
  field_simp
  ring

/-- At every speed strictly below one there are only finitely many
exceptions to the energy bound in this sector. -/
theorem finite_below (hx : 0 < x) (he : ∀ i, 0 ≤ e i) (hp : ∀ i, e i ≤ p i)
    (hc : 0 < c) (hw : Summable fun i => Real.exp (-x * e i + c * p i))
    (hu : 0 ≤ u) (hu' : u < 1) (ha : ∀ v ∈ Icc 0 u, AnalyticAt ℂ F v)
    (hs : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun i => term x (e i) (p i) z) (F z)) :
    {i | e i ≤ u * p i}.Finite := by
  have H := (summable_term hx he hp hc hw hu hu' ha hs).tendsto_cofinite_zero
  have h := H.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
  refine (eventually_cofinite.mp h).subset ?_
  intro i hi
  change e i ≤ u * p i at hi
  change ¬ ‖term x (e i) (p i) u‖ < 1
  rw [norm_term _ _ _ hu', not_lt, Real.one_le_exp_iff]
  apply mul_nonneg (by positivity)
  apply sub_nonneg.mpr
  rw [le_div_iff₀ (by linarith : 0 < 1-u)]
  linarith [mul_le_mul_of_nonneg_right hi (sq_nonneg (1-u)),
    mul_nonneg (show 0 ≤ p i by linarith [hp i, he i])
      (mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu'.le))]

end Mettapedia.QuantumTheory.YangMills.ThermalRapidity
