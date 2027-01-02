import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Parity comparison under errors in conditional odds

Consider a finite ensemble with operations that reverse an overall sign.
For each operation record a local sign which it reverses and the others
preserve. An estimate of the odds along one operation has a smaller
effect on the conditional mean when that mean is close to an endpoint.
Keeping this factor makes the accumulated error telescope.

The operations need not commute. An integrated error bound suffices.
One application is to pairs of periodic words, where an exchange of the
two continuations at any chosen row changes the number of cycles.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory Finset Real

namespace Mettapedia.ProbabilityTheory.ParityComparison

variable {ι Ω : Type*} [Fintype Ω]

/-- The absolute errors are summed before comparing with the total weight.
This allows the exceptional pairs to depend on the operation. -/
def Residual (w x : Ω → ℝ) (τ : Equiv.Perm Ω) (b ε : ℝ) : Prop :=
  ∑ z, |x z * (w z - w (τ z)) - b * (w z + w (τ z))| ≤
    2 * ε * (1 - |b|) * ∑ z, w z

theorem remove {w x : Ω → ℝ} {τ : Equiv.Perm Ω} {b ε : ℝ}
    (h : Residual w x τ b ε) (hx : ∀ z, x (τ z) = -x z)
    (g : Ω → ℝ) (hg : ∀ z, |g z| ≤ 1) (hi : ∀ z, g (τ z) = g z) :
    |(∑ z, g z * x z * w z) - b * ∑ z, g z * w z| ≤
      ε * (1 - |b|) * ∑ z, w z := by
  let R z := x z * (w z - w (τ z)) - b * (w z + w (τ z))
  have hr : |∑ z, g z * R z| ≤ 2 * ε * (1 - |b|) * ∑ z, w z := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ h)
    refine sum_le_sum fun z _ => ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hg z)
  have he : ∑ z, g z * R z =
      2 * ((∑ z, g z * x z * w z) - b * ∑ z, g z * w z) := by
    let F z := g z * x z * w z - b * (g z * w z)
    calc
      _ = ∑ z, (F z + F (τ z)) := by
        refine sum_congr rfl fun z _ => ?_
        simp only [F, R, hi, hx]
        ring
      _ = _ := by
        rw [sum_add_distrib, Equiv.sum_comp τ F]
        simp only [F, sum_sub_distrib, ← mul_sum]
        ring
  rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hr
  linarith only [hr]

/-- An arbitrary subset of sign reversals can be used. The residual term
has coefficient at most one regardless of the number of operations. -/
theorem parity (s : Finset ι) (w : Ω → ℝ) (hw : ∀ z, 0 ≤ w z)
    (x : ι → Ω → ℝ) (τ : ι → Equiv.Perm Ω) (b : ι → ℝ) (ε : ℝ)
    (hx : ∀ i ∈ s, ∀ z, |x i z| = 1)
    (ht : ∀ i ∈ s, ∀ z, x i (τ i z) = -x i z)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ z, x i (τ j z) = x i z)
    (hr : ∀ i ∈ s, Residual w (x i) (τ i) (b i) ε)
    (f : Ω → ℝ) (hf : ∀ z, |f z| ≤ 1) (hflip : ∀ i ∈ s, ∀ z, f (τ i z) = -f z) :
    |∑ z, f z * w z| ≤
      ((∏ i ∈ s, |b i|) + ε * (1 - ∏ i ∈ s, |b i|)) * ∑ z, w z := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    simp only [prod_empty, sub_self, mul_zero, add_zero, one_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
    rw [abs_mul, abs_of_nonneg (hw z)]
    exact mul_le_of_le_one_left (hw z) (hf z)
  | @insert i s hi ih =>
    have mi := mem_insert_self i s
    have ms (j) (hj : j ∈ s) : j ∈ insert i s := mem_insert_of_mem hj
    let g z := f z * x i z
    have hg (z) : |g z| ≤ 1 := by simpa [g, abs_mul, hx i mi] using hf z
    have gi (z) : g (τ i z) = g z := by simp [g, ht i mi, hflip i mi]
    have gs (j) (hj : j ∈ s) (z) : g (τ j z) = -g z := by
      have hne : i ≠ j := by rintro rfl; contradiction
      simp [g, hc i mi j (ms j hj) hne, hflip j (ms j hj)]
    have hh := ih (fun j hj => hx j (ms j hj)) (fun j hj => ht j (ms j hj))
      (fun j hj k hk => hc j (ms j hj) k (ms k hk))
      (fun j hj => hr j (ms j hj)) g hg gs
    have he (z) : g z * x i z = f z := by
      have hsq : x i z * x i z = 1 := by
        rw [← sq, ← sq_abs, hx i mi, one_pow]
      rw [show g z = f z * x i z from rfl, mul_assoc, hsq, mul_one]
    have h := remove (hr i mi) (ht i mi) g hg gi
    simp_rw [he] at h
    rw [prod_insert hi]
    have h' := (abs_sub_abs_le_abs_sub _ _).trans h
    rw [abs_mul] at h'
    linarith only [h', mul_le_mul_of_nonneg_left hh (abs_nonneg (b i))]

/-- Mean of a sign with log odds d in favor of its negative value. -/
def bias (d : ℝ) : ℝ := (1 - exp d) / (1 + exp d)

theorem bias_le (d : ℝ) : |bias d| ≤ 1 - exp (-|d|) := by
  have ha : exp (-|d|) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  have hb : exp (-|d|) ≤ exp d := exp_le_exp.mpr (neg_abs_le _)
  have hc : exp (-|d|) * exp d ≤ 1 := by
    rw [← exp_add, exp_le_one_iff]
    linarith only [le_abs_self d]
  unfold bias
  rw [abs_div, abs_of_pos (by positivity : 0 < 1 + exp d),
    div_le_iff₀ (by positivity)]
  have he := mul_le_of_le_one_left (exp_pos d).le ha
  exact abs_le.mpr ⟨by linarith only [ha, hc], by linarith only [hb, he]⟩

theorem pair {r u v ε : ℝ} (hr : 0 < r) (hu : 0 ≤ u) (hv : 0 ≤ v) (he : 0 ≤ ε)
    (h₁ : v ≤ (1 + ε) * (r*u)) (h₂ : r*u ≤ (1 + ε) * v) :
    |(u - v) - (1 - r) / (1 + r) * (u + v)| ≤
      ε * (1 - |(1 - r) / (1 + r)|) * (u + v) := by
  have hd : 0 < 1+r := by positivity
  have hs : |r*u-v| ≤ ε * (r*u) := by
    apply abs_le.mpr
    constructor
    · linarith only [h₁]
    rcases le_total v (r*u) with h|h
    · linarith only [h₂, mul_le_mul_of_nonneg_left h he]
    · linarith only [h, show 0 ≤ ε*(r*u) by positivity]
  have ht : |r*u-v| ≤ ε * v := by
    apply abs_le.mpr
    constructor
    · rcases le_total v (r*u) with h|h
      · linarith only [h, show 0 ≤ ε*v by positivity]
      · linarith only [h₁, mul_le_mul_of_nonneg_left h he]
    · linarith only [h₂]
  rw [show (u-v) - (1-r)/(1+r)*(u+v) = 2 * (r*u-v) / (1+r) by
        field_simp; ring,
    abs_div, abs_div, abs_of_pos hd, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    div_le_iff₀ hd]
  rw [show ε * (1 - |1 - r| / (1+r)) * (u+v) * (1+r) =
      ε * ((1+r) - |1-r|) * (u+v) by field_simp]
  rcases le_total r 1 with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [hs, show 0 ≤ ε * r * v by positivity]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [ht, show 0 ≤ ε * u by positivity]

theorem residual_of_log {w x : Ω → ℝ} {τ : Equiv.Perm Ω} {d δ : ℝ}
    (hw : ∀ z, 0 < w z) (hx : ∀ z, |x z| = 1) (ht : ∀ z, x (τ z) = -x z)
    (hinv : Function.Involutive τ) (hd : 0 ≤ δ)
    (h : ∀ z, x z = 1 → |log (w (τ z)) - log (w z) - d| ≤ δ) :
    Residual w x τ (bias d) (exp δ - 1) := by
  have hpos (z) (hz : x z = 1) :
      |(w z - w (τ z)) - bias d * (w z + w (τ z))| ≤
        (exp δ - 1) * (1 - |bias d|) * (w z + w (τ z)) := by
    have hh := abs_le.mp (h z hz)
    refine pair (exp_pos _) (hw z).le (hw _).le
      (sub_nonneg.mpr (one_le_exp_iff.mpr hd)) ?_ ?_
    · have a := exp_le_exp.mpr
        (show log (w (τ z)) ≤ δ + (d + log (w z)) by linarith only [hh.2])
      rw [exp_log (hw _), exp_add, exp_add, exp_log (hw _)] at a
      simpa only [add_sub_cancel] using a
    · have a := exp_le_exp.mpr
        (show d + log (w z) ≤ δ + log (w (τ z)) by linarith only [hh.1])
      rw [exp_add, exp_add, exp_log (hw _), exp_log (hw _)] at a
      simpa only [add_sub_cancel] using a
  unfold Residual
  calc
    _ ≤ ∑ z, (exp δ - 1) * (1 - |bias d|) * (w z + w (τ z)) := by
      refine sum_le_sum fun z _ => ?_
      rcases eq_or_eq_neg_of_abs_eq (hx z) with hz|hz
      · rw [hz, one_mul]
        exact hpos z hz
      · have hh := hpos (τ z) (by rw [ht, hz, neg_neg])
        rw [hinv z, add_comm (w (τ z))] at hh
        rw [hz, neg_one_mul, neg_sub]
        exact hh
    _ = _ := by
      rw [← mul_sum, sum_add_distrib, Equiv.sum_comp τ w]
      ring

/-- Control the parity imbalance by the total chance of using a less
favored orientation. There is no cardinality factor on the log error. -/
theorem log_odds (s : Finset ι) (w : Ω → ℝ) (hw : ∀ z, 0 < w z)
    (x : ι → Ω → ℝ) (τ : ι → Equiv.Perm Ω) (d : ι → ℝ) {δ : ℝ} (hd : 0 ≤ δ)
    (hx : ∀ i ∈ s, ∀ z, |x i z| = 1)
    (ht : ∀ i ∈ s, ∀ z, x i (τ i z) = -x i z)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ z, x i (τ j z) = x i z)
    (hinv : ∀ i ∈ s, Function.Involutive (τ i))
    (h : ∀ i ∈ s, ∀ z, x i z = 1 → |log (w (τ i z)) - log (w z) - d i| ≤ δ)
    (f : Ω → ℝ) (hf : ∀ z, |f z| ≤ 1) (hflip : ∀ i ∈ s, ∀ z, f (τ i z) = -f z) :
    |∑ z, f z * w z| ≤ (exp (-(∑ i ∈ s, exp (-|d i|))) + (exp δ - 1)) * ∑ z, w z := by
  refine (parity s w (fun z => (hw z).le) x τ (bias ∘ d) (exp δ - 1) hx ht hc
    (fun i hi => residual_of_log hw (hx i hi) (ht i hi) (hinv i hi) hd (h i hi))
    f hf hflip).trans ?_
  refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (sum_nonneg fun z _ => (hw z).le)
  · rw [← sum_neg_distrib, exp_sum]
    refine prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => (bias_le (d i)).trans ?_
    linarith only [add_one_le_exp (-exp (-|d i|))]
  · have hp : 0 ≤ ∏ i ∈ s, |(bias ∘ d) i| := prod_nonneg fun i _ => abs_nonneg _
    exact mul_le_of_le_one_right (sub_nonneg.mpr (one_le_exp_iff.mpr hd)) (by linarith)

/-- A bound on the mean cost suffices. -/
theorem sum_rates (s : Finset ι) (d : ι → ℝ) (B : ℝ)
    (h : ∑ i ∈ s, |d i| ≤ s.card * B) :
    s.card * exp (-B) ≤ ∑ i ∈ s, exp (-|d i|) := by
  have ha (i : ι) : (B - |d i| + 1) * exp (-B) ≤ exp (-|d i|) := by
    refine (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos (-B)).le).trans ?_
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)
  refine le_trans ?_ (sum_le_sum (s := s) fun i _ => ha i)
  rw [← sum_mul, sum_add_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [h]) (exp_pos _).le

/-- Twice the total weight of the positive sign when f is sign-valued. -/
def side (w f : Ω → ℝ) : ℝ := ∑ z, (1 + f z) * w z

theorem side_nonneg {w f : Ω → ℝ} (hw : ∀ z, 0 ≤ w z) (hf : ∀ z, |f z| ≤ 1) :
    0 ≤ side w f :=
  sum_nonneg fun z _ => mul_nonneg (by linarith only [(abs_le.mp (hf z)).1]) (hw z)

theorem side_compare {w f : Ω → ℝ} {a : ℝ}
    (h : (∑ z, f z * w z) ≤ a * ∑ z, w z) :
    (1 - a) * side w f ≤ (1 + a) * side w (-f) := by
  simp only [side, Pi.neg_apply, neg_mul, add_mul, one_mul, sum_add_distrib, sum_neg_distrib]
  linarith only [h]

theorem numerical {N δ : ℝ} (hN : 10 ≤ N) (hd : δ ≤ 2/1000) :
    exp (-N) + (exp δ - 1) ≤ 1/250 := by
  have h₀ : (2:ℝ)^10 ≤ exp 10 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1]) 10
    rw [← exp_nat_mul] at hh
    norm_num at hh ⊢
    exact hh
  have hh : exp (-N) ≤ (1:ℝ) / 1024 := by
    rw [exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by norm_num) (le_trans ?_ (exp_le_exp.mpr hN))
    norm_num at h₀
    exact h₀
  have h₂ := (exp_le_exp.mpr hd).trans
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
  linarith only [hh, h₂]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem side_integrable {W : X → Ω → ℝ} (hi : ∀ z, Integrable (fun u => W u z) μ)
    (f : Ω → ℝ) : Integrable (fun u => side (W u) f) μ :=
  integrable_finsetSum _ fun z _ => (hi z).const_mul _

theorem side_integral {W : X → Ω → ℝ} (hi : ∀ z, Integrable (fun u => W u z) μ)
    (f : Ω → ℝ) (hf : ∀ z, |f z| = 1)
    (τ : Equiv.Perm Ω) (ht : ∀ z, f (τ z) = -f z)
    (A : ℝ) (ha : ∀ z, f z = 1 → (∫ u, W u z ∂μ) = A) :
    (∫ u, side (W u) f ∂μ) = Fintype.card Ω * A := by
  have hzero : ∑ z, f z = 0 := by
    have hh := Equiv.sum_comp τ f
    simp_rw [ht, sum_neg_distrib] at hh
    linarith
  unfold side
  rw [integral_finsetSum _ (fun z _ => (hi z).const_mul (1 + f z))]
  calc
    _ = ∑ z, (1 + f z) * A := by
      refine sum_congr rfl fun z _ => ?_
      rw [integral_const_mul]
      rcases eq_or_eq_neg_of_abs_eq (hf z) with hz | hz
      · rw [ha z hz]
      · simp [hz]
    _ = _ := by simp [← sum_mul, sum_add_distrib, hzero]

/-- Integrate only on a good event for the positive sign. In particular no
control of the odds under the negative law is required. The subset of
operations used and the choices of slopes can depend on the record. -/
theorem switch_test [Nonempty Ω]
    {W : X → Ω → ℝ} (hi : ∀ z, Integrable (fun u => W u z) μ)
    (hw : ∀ u z, 0 < W u z)
    (x : ι → Ω → ℝ) (τ : ι → Equiv.Perm Ω)
    (hx : ∀ i z, |x i z| = 1) (ht : ∀ i z, x i (τ i z) = -x i z)
    (hc : ∀ i j, i ≠ j → ∀ z, x i (τ j z) = x i z)
    (hinv : ∀ i, Function.Involutive (τ i))
    (f : Ω → ℝ) (hf : ∀ z, |f z| = 1) (hflip : ∀ i z, f (τ i z) = -f z)
    (i₀ : ι) (A B : ℝ)
    (ha : ∀ z, f z = 1 → (∫ u, W u z ∂μ) = A)
    (hb : ∀ z, f z = -1 → (∫ u, W u z ∂μ) = B)
    (G : Set X) (hG : MeasurableSet G)
    (hp : 999 / 1000 * (∫ u, side (W u) f ∂μ) ≤ ∫ u in G, side (W u) f ∂μ)
    (h : ∀ u ∈ G, ∃ (s : Finset ι) (d : ι → ℝ), 10 ≤ ∑ i ∈ s, exp (-|d i|) ∧
      ∀ i ∈ s, ∀ z, x i z = 1 →
        |log (W u (τ i z)) - log (W u z) - d i| ≤ 2/1000) :
    99 / 100 * A ≤ B := by
  have he := side_integral hi f hf (τ i₀) (hflip i₀) A ha
  have ho := side_integral hi (-f) (fun z => by simp [hf]) (τ i₀)
    (fun z => by simp [hflip]) B (fun z hz => hb z (by rw [Pi.neg_apply] at hz; linarith only [hz]))
  have he₀ : 0 ≤ ∫ u, side (W u) f ∂μ :=
    integral_nonneg fun u => side_nonneg (fun z => (hw u z).le) (fun z => (hf z).le)
  have ho₀ (u) : 0 ≤ side (W u) (-f) :=
    side_nonneg (fun z => (hw u z).le) (fun z => by simp [hf])
  have hi₀ := side_integrable hi f
  have hi₁ := side_integrable hi (-f)
  have hgood (u) (hu : u ∈ G) :
      (1 - 1/250) * side (W u) f ≤ (1 + 1/250) * side (W u) (-f) := by
    obtain ⟨s,d,hd,hl⟩ := h u hu
    apply side_compare
    refine (le_abs_self _).trans ((log_odds s (W u) (hw u) x τ d
      (by norm_num : (0 : ℝ) ≤ 2/1000) (fun i _ => hx i) (fun i _ => ht i)
      (fun i _ j _ => hc i j) (fun i _ => hinv i) hl f
      (fun z => (hf z).le) (fun i _ => hflip i)).trans ?_)
    exact mul_le_mul_of_nonneg_right (numerical hd le_rfl) (sum_nonneg fun z _ => (hw u z).le)
  have hh := setIntegral_mono_on (hi₀.integrableOn.const_mul (1 - 1/250))
    (hi₁.integrableOn.const_mul (1 + 1/250)) (s := G) hG hgood
  rw [integral_const_mul, integral_const_mul] at hh
  have hu := setIntegral_le_integral hi₁ (Filter.Eventually.of_forall ho₀) (s := G)
  have hc : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hc
  rw [← mul_assoc, mul_comm _ (99/100), mul_assoc, ← he, ← ho]
  linarith only [hu, he₀, hp, hh]

end Mettapedia.ProbabilityTheory.ParityComparison
