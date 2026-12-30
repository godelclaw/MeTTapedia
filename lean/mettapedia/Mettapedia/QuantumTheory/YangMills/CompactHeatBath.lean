import Mettapedia.QuantumTheory.YangMills.WilsonBlockElimination

/-!
# Variance comparison for compact Gibbs systems

For positive continuous weights, bounds on four density values suffice
to control the sum of heat bath projections. We prove the variance
inequality by iterating single-coordinate oscillations and doubling
the exponent in a covariance. No estimate on the dimension of a
space of observables is needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset Filter Topology
open Function (update)

namespace Mettapedia.QuantumTheory.YangMills.CompactHeatBath

open WilsonBlockElimination
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

section Estimates

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]

/-- Covariance growth along a symmetric iteration forces a lower bound
on the variance growth rate of one orbit. -/
theorem symmetric_rate (W : C(X,ℝ)) (hW : ∀ x, 0 < W x)
    (T : C(X,ℝ) → C(X,ℝ))
    (hT : ∀ f g, covariance μ W (T f) g = covariance μ W f (T g))
    (f : C(X,ℝ)) {r : ℝ} (hr : 0 ≤ r) {M : ℝ}
    (h : ∀ n : ℕ, covariance μ W (T^[n] f) (T^[n] f) ≤ (r^n)^2 * M) :
    covariance μ W f (T f) ≤ r * covariance μ W f f := by
  let c (n : ℕ) := covariance μ W f (T^[n] f)
  have he (n : ℕ) (g : C(X,ℝ)) :
      covariance μ W (T^[n] f) g = covariance μ W f (T^[n] g) := by
    induction n generalizing g with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', hT, ih, Function.iterate_succ_apply]
  have hsq (n : ℕ) : c n ^ 2 ≤ c 0 * c (n+n) := by
    have H := covariance_sq_le μ W f (T^[n] f) hW
    rw [he] at H
    simpa only [c, Function.iterate_zero_apply, Function.iterate_add_apply] using H
  by_contra! hfail
  have h1 : r * c 0 < c 1 := hfail
  have h0 : 0 < c 0 := by
    rcases (covariance_self_nonneg μ W f hW).eq_or_lt with hz | hp
    · change 0 = c 0 at hz
      have hh := hsq 1
      rw [← hz, zero_mul] at hh
      rw [← hz, mul_zero] at h1
      exact False.elim ((not_le.mpr (sq_pos_of_pos h1)) hh)
    · exact hp
  let a := c 1 / c 0
  have ha : r < a := (lt_div_iff₀ h0).mpr h1
  have hpa := hr.trans_lt ha
  have hl (N : ℕ) : ∃ n : ℕ, N < n ∧ a^n * c 0 ≤ c n := by
    induction N with
    | zero =>
      exact ⟨1, Nat.zero_lt_one, (show a^1 * c 0 = c 1 by rw [pow_one, div_mul_cancel₀ _ h0.ne']).le⟩
    | succ N ih =>
      obtain ⟨n, hn, hh⟩ := ih
      refine ⟨n+n, by omega, le_of_mul_le_mul_left ?_ h0⟩
      refine le_trans ?_ (hsq n)
      rw [pow_add, show c 0 * (a^n * a^n * c 0) = (a^n * c 0)^2 by ring]
      exact pow_le_pow_left₀ (by positivity) hh 2
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hr hpa.le) ((div_lt_one hpa).mpr ha)).pow 2 |>.mul_const M
  rw [zero_pow (by decide : 2 ≠ 0), zero_mul] at ht
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds h0))
  obtain ⟨n, hn, hh⟩ := hl N
  have hv := (hsq n).trans (mul_le_mul_of_nonneg_left (show c (n+n) ≤ (r^n)^2 * M by
    have H := h n
    rw [he] at H
    unfold c
    rwa [Function.iterate_add_apply]) h0.le)
  have hx : (a^n)^2 * c 0 ≤ (r^n)^2 * M := by
    apply le_of_mul_le_mul_left _ h0
    rw [show c 0 * ((a^n)^2 * c 0) = (a^n * c 0)^2 by ring]
    exact (pow_le_pow_left₀ (by positivity) hh 2).trans hv
  have hh' := hN n hn.le
  simp only [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < (a^n)^2)] at hh'
  exact (not_lt.mpr hx) (by rwa [mul_comm _ (c 0)])


private lemma abs_integral_le (A : C(X,ℝ)) {f : X → ℝ}
    (hf : Continuous f) {c : ℝ} (hc : ∀ x, |f x| ≤ c * A x) :
    |∫ x, f x ∂μ| ≤ c * ∫ x, A x ∂μ := by
  rw [← integral_const_mul]
  have h := norm_integral_le_integral_norm (μ := μ) f
  simp only [Real.norm_eq_abs] at h
  exact h.trans (integral_mono (integrable_continuous_fun _ hf.abs)
    (integrable_continuous_fun _ (by fun_prop)) hc)

private lemma expectation_smul (A : C(X,ℝ)) (d : ℝ) (f : C(X,ℝ)) :
    expectation μ A (d • f) = d * expectation μ A f :=
  map_smul (expectationLinear μ A) d f

/-- Oscillation of a test times the four-value error controls the
change in its normalized expectation. -/
theorem expectation_comparison (A B : C(X,ℝ)) (hA : ∀ x, 0 < A x) (hB : ∀ x, 0 < B x)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x y, |A x * B y - B x * A y| ≤ c * (B x * A y))
    (f : C(X,ℝ)) {L : ℝ} (hf : ∀ x y, |f x - f y| ≤ L) :
    |expectation μ A f - expectation μ B f| ≤ c * L := by
  let a := ∫ x, A x ∂μ
  let b := ∫ x, B x ∂μ
  have ha : 0 < a := partition_pos μ A hA
  have hb : 0 < b := partition_pos μ B hB
  have hpt (x : X) : |A x * b - B x * a| ≤ c * B x * a := by
    have H := abs_integral_le μ A (f := fun y ↦ A x * B y - B x * A y)
      (by fun_prop) (c := c * B x) (fun y ↦ by rw [mul_assoc]; exact h x y)
    rw [integral_sub (integrable_continuous_fun _ (by fun_prop))
      (integrable_continuous_fun _ (by fun_prop)), integral_const_mul, integral_const_mul] at H
    exact H
  let g := centered μ B f
  have hg (x : X) : |g x| ≤ L := by
    have H := abs_expectation_le μ B (ContinuousMap.const X (f x) - f) hB
      (C := L) (fun y ↦ hf x y)
    rw [expectation_sub, show ContinuousMap.const X (f x) = (f x) • (1 : C(X,ℝ)) by
      ext; simp, expectation_smul, expectation_one μ B hB, mul_one] at H
    simpa only [g, centered, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      ContinuousMap.one_apply, smul_eq_mul, mul_one] using H
  have H := abs_integral_le μ B (f := fun x ↦ b * (A x * g x) - a * (B x * g x))
    (by fun_prop) (c := c * L * a) fun x ↦ by
      rw [show b * (A x * g x) - a * (B x * g x) = (A x * b - B x * a) * g x by ring, abs_mul]
      exact (mul_le_mul (hpt x) (hg x) (abs_nonneg _) (by have := hB x; positivity)).trans_eq (by ring)
  rw [integral_sub (integrable_continuous_fun _ (by fun_prop))
    (integrable_continuous_fun _ (by fun_prop)), integral_const_mul, integral_const_mul] at H
  have h0 : (∫ x, B x * g x ∂μ) = 0 :=
    (div_eq_zero_iff.mp (expectation_centered μ B f hB)).resolve_right hb.ne'
  rw [h0, mul_zero, sub_zero, abs_mul, abs_of_pos hb] at H
  have he : expectation μ A g = expectation μ A f - expectation μ B f := by
    unfold g centered
    rw [expectation_sub, expectation_smul, expectation_one μ A hA, mul_one]
  rw [← he, expectation, abs_div, abs_of_pos ha, div_le_iff₀ ha]
  exact le_of_mul_le_mul_left (H.trans_eq (mul_comm _ b)) hb

end Estimates

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace E]

/-- A bound for the oscillation at any one site. -/
def Osc (f : C(ι → E,ℝ)) (L : ℝ) :=
  ∀ (i : ι) (v : ι → E) (x : E), |f (update v i x) - f v| ≤ L

/-- A four-value estimate. Row j describes the effect of conditioning
on a new value at j on the other one-site laws. -/
def Cross (W : C(ι → E,ℝ)) (c : ι → ι → ℝ) :=
  ∀ (j i : ι), i ≠ j → ∀ (v : ι → E) (y x z : E),
    |W (update (update v j y) i x) * W (update v i z) -
     W (update v i x) * W (update (update v j y) i z)| ≤
     c j i * (W (update v i x) * W (update (update v j y) i z))

omit [Fintype ι] in
lemma Osc.bound {f : C(ι → E,ℝ)} {L : ℝ} (h : Osc f L) (v w : ι → E)
    (s : Finset ι) (hs : ∀ i ∉ s, v i = w i) :
    |f v - f w| ≤ (s.card:ℝ) * L := by
  induction s using Finset.induction_on generalizing v with
  | empty =>
    have hv : v = w := funext fun i ↦ hs i (notMem_empty i)
    simp [hv]
  | @insert i s hi ih =>
    have he (j : ι) (hj : j ∉ s) : update v i (w i) j = w j := by
      by_cases hji : j = i
      · subst j; simp
      rw [Function.update_of_ne hji, hs j (by simp [hji, hj])]
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    apply (abs_sub_le _ (f (update v i (w i))) _).trans
    rw [abs_sub_comm (f v)]
    exact add_le_add (h i v _) (ih _ he)

/-- Lift a test to an extra variable by replacing its i-th argument. -/
def replaceAt (i : ι) (f : C(ι → E,ℝ)) : C((ι → E) × E,ℝ) :=
  ⟨fun p ↦ f (update p.1 i p.2), f.continuous.comp (by
    apply continuous_pi
    intro j
    by_cases h : j = i
    · subst j; simp; fun_prop
    · simp [Function.update_of_ne h]; fun_prop)⟩

variable [CompactSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (W : C(ι → E,ℝ)) (hW : ∀ v, 0 < W v)

/-- Exact conditional expectation over one coordinate. -/
def refresh (i : ι) (f : C(ι → E,ℝ)) : C(ι → E,ℝ) :=
  project ν (replaceAt i W) (fun p ↦ show 0 < (replaceAt i W) p from hW _) (replaceAt i f)

lemma refresh_fixed (i : ι) (f : C(ι → E,ℝ)) (v : ι → E) (y : E) :
    refresh ν W hW i f (update v i y) = refresh ν W hW i f v := by
  simp only [refresh, project_apply]
  have h (g : C(ι → E,ℝ)) :
      (replaceAt i g).curry (update v i y) = (replaceAt i g).curry v := by
    ext x
    change g (update (update v i y) i x) = g (update v i x)
    rw [Function.update_idem]
  rw [h W, h f]

lemma refresh_bound {c : ι → ι → ℝ} (hc : ∀ j i, i ≠ j → 0 ≤ c j i)
    (hcross : Cross W c) {L : ℝ} {f : C(ι → E,ℝ)} (hf : Osc f L)
    {i j : ι} (hij : i ≠ j) (v : ι → E) (y : E) :
    |refresh ν W hW i f (update v j y) - refresh ν W hW i f v| ≤ L + c j i * L := by
  let w := update v j y
  let A := (replaceAt i W).curry w
  let B := (replaceAt i W).curry v
  let g := (replaceAt i f).curry v
  let g' := (replaceAt i f).curry w
  have ha (x) : 0 < A x := hW _
  have hb (x) : 0 < B x := hW _
  change |expectation ν A g' - expectation ν B g| ≤ _
  refine (abs_sub_le _ (expectation ν A g) _).trans (add_le_add ?_ ?_)
  · rw [← expectation_sub]
    refine abs_expectation_le ν A _ ha fun x ↦ ?_
    change |f (update (update v j y) i x) - f (update v i x)| ≤ _
    rw [Function.update_comm hij.symm]
    exact hf _ _ _
  · refine expectation_comparison ν A B ha hb (hc j i hij) (hcross j i hij v y) g fun x z ↦ ?_
    change |f (update v i x) - f (update v i z)| ≤ _
    simpa only [Function.update_idem] using hf i (update v i z) x

/-- Sum of the one-site heat bath projections. -/
def scan (f : C(ι → E,ℝ)) := ∑ i, refresh ν W hW i f

lemma scan_bound [Nonempty ι] {c : ι → ι → ℝ} (hc : ∀ j i, i ≠ j → 0 ≤ c j i)
    (hcross : Cross W c) {r : ℝ} (hr : ∀ j, ∑ i ∈ univ.erase j, c j i ≤ r)
    {L : ℝ} (hL : 0 ≤ L) {f : C(ι → E,ℝ)} (hf : Osc f L) :
    Osc (scan ν W hW f) (((Fintype.card ι:ℝ) - 1 + r) * L) := by
  intro j v y
  simp only [scan, ContinuousMap.sum_apply, ← sum_sub_distrib]
  rw [← sum_erase_add _ _ (mem_univ j), refresh_fixed, sub_self, add_zero]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun i hi ↦ refresh_bound ν W hW hc hcross hf (mem_erase.mp hi).1 v y)).trans ?_)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul,
    card_erase_of_mem (mem_univ j), card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one, add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hr j) hL)

variable (μ : Measure (ι → E)) [IsProbabilityMeasure μ]

/-- Refreshing a coordinate with the reference law preserves the reference product. -/
def Stationary :=
  ∀ (i : ι) (g : C(ι → E,ℝ)), (∫ v, ∫ x, g (update v i x) ∂ν ∂μ) = ∫ v, g v ∂μ

omit [IsProbabilityMeasure μ] in
lemma preserve_product (hμ : Stationary ν μ)
    (i : ι) (f g : C(ι → E,ℝ)) (hg : ∀ v x, g (update v i x) = g v) :
    expectation μ W (f * g) = expectation μ W (refresh ν W hW i f * g) := by
  have he (f : C(ι → E,ℝ)) : expectation μ W (f * g) =
      (∫ v, (∫ x, W (update v i x) * f (update v i x) ∂ν) * g v ∂μ) / ∫ v, W v ∂μ := by
    have H := hμ i (W * f * g)
    simp only [ContinuousMap.mul_apply, hg, integral_mul_const] at H
    rw [H]
    simp only [expectation, ContinuousMap.mul_apply, mul_assoc]
  rw [he, he]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  simp only [refresh_fixed, integral_mul_const]
  have hp : 0 < ∫ x, W (update v i x) ∂ν :=
    partition_pos ν ((replaceAt i W).curry v) (fun x ↦ hW _)
  rw [refresh, project_apply, expectation]
  exact congrArg (· * g v) (mul_div_cancel₀ _ hp.ne').symm


omit [IsProbabilityMeasure μ] in
lemma refresh_mean (hμ : Stationary ν μ) (i : ι) (f : C(ι → E,ℝ)) :
    expectation μ W f = expectation μ W (refresh ν W hW i f) := by
  simpa only [mul_one] using preserve_product ν W hW μ hμ i f 1 (fun _ _ ↦ rfl)

lemma scan_symmetric (hμ : Stationary ν μ) (f g : C(ι → E,ℝ)) :
    covariance μ W (scan ν W hW f) g = covariance μ W f (scan ν W hW g) := by
  simp only [scan, covariance, sum_mul, mul_sum, expectation_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← refresh_mean ν W hW μ hμ i f, ← refresh_mean ν W hW μ hμ i g,
    mul_comm (refresh ν W hW i f), preserve_product ν W hW μ hμ i g _ (refresh_fixed ν W hW i f),
    preserve_product ν W hW μ hμ i f _ (refresh_fixed ν W hW i g), mul_comm]

include hW in
lemma variance_of_osc {L : ℝ} (hL : 0 ≤ L) {f : C(ι → E,ℝ)} (hf : Osc f L) :
    covariance μ W f f ≤ ((Fintype.card ι:ℝ) * L)^2 := by
  rw [← covariance_centered μ W f f hW]
  refine covariance_self_le_sq μ W _ hW (by positivity) fun v ↦ ?_
  have h (x) : |(ContinuousMap.const (ι → E) (f v) - f) x| ≤ (Fintype.card ι:ℝ) * L :=
    hf.bound v x univ (by simp)
  have he := abs_expectation_le μ W _ hW h
  rw [expectation_sub, show ContinuousMap.const (ι → E) (f v) = (f v) • (1 : C(ι → E,ℝ)) by
    ext; simp, expectation_smul, expectation_one μ W hW, mul_one] at he
  simpa only [centered, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    ContinuousMap.one_apply, smul_eq_mul, mul_one] using he

/-- Dobrushin variance comparison with a four-value influence matrix. -/
theorem poincare [Nonempty ι] (hμ : Stationary ν μ) {c : ι → ι → ℝ}
    (hc : ∀ j i, i ≠ j → 0 ≤ c j i) (hcross : Cross W c)
    {r : ℝ} (hr : 0 ≤ r) (hrow : ∀ j, ∑ i ∈ univ.erase j, c j i ≤ r)
    (f : C(ι → E,ℝ)) :
    (1-r) * covariance μ W f f ≤ ∑ i,
      (covariance μ W f f - covariance μ W f (refresh ν W hW i f)) := by
  let a := (Fintype.card ι:ℝ) - 1 + r
  let L := 2 * ‖f‖
  let T := scan ν W hW
  have ha : 0 ≤ a := add_nonneg
    (sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos (α := ι))) hr
  have hL : 0 ≤ L := by unfold L; positivity
  have h (n : ℕ) : Osc (T^[n] f) (a^n * L) := by
    induction n with
    | zero =>
      rw [pow_zero, one_mul, Function.iterate_zero_apply]
      intro i v x
      exact (abs_sub _ _).trans ((add_le_add (f.norm_coe_le_norm _)
        (f.norm_coe_le_norm _)).trans_eq (two_mul ‖f‖).symm)
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact scan_bound ν W hW hc hcross hrow (by positivity) ih
  have H := symmetric_rate μ W hW T (scan_symmetric ν W hW μ hμ) f ha
    (M := ((Fintype.card ι:ℝ) * L)^2) fun n ↦
    (variance_of_osc W hW μ (by positivity) (h n)).trans_eq (by ring)
  have he : covariance μ W f (T f) = ∑ i, covariance μ W f (refresh ν W hW i f) := by
    simp only [T, scan, covariance, mul_sum, expectation_sum, sum_sub_distrib]
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← he]
  unfold a at H
  linarith


lemma prediction_cost (hμ : Stationary ν μ)
    (i : ι) (f g : C(ι → E,ℝ)) (hg : ∀ v x, g (update v i x) = g v) :
    covariance μ W f f - covariance μ W f (refresh ν W hW i f) ≤
      expectation μ W ((f - g) ^ 2) := by
  let p := refresh ν W hW i f
  have hp := expectation_nonneg μ W ((p - g) ^ 2) hW (fun x ↦ sq_nonneg _)
  have he : expectation μ W (f * p) = expectation μ W (p * p) :=
    preserve_product ν W hW μ hμ i f p (refresh_fixed ν W hW i f)
  have hg' := preserve_product ν W hW μ hμ i f g hg
  have hmean : expectation μ W p = expectation μ W f := (refresh_mean ν W hW μ hμ i f).symm
  change covariance μ W f f - covariance μ W f p ≤ _
  simp only [covariance, sq, sub_mul, mul_sub, expectation_sub, mul_comm g p, mul_comm g f,
    he, hmean, hg', show refresh ν W hW i f = p by rfl] at hp ⊢
  linarith

/-- Comparison with an independent replacement, averaged over any
one-site reference draw. The conditional expectation minimizes the error. -/
theorem replacement (hμ : Stationary ν μ) (i : ι) (f : C(ι → E,ℝ)) :
    (covariance μ W f f - covariance μ W f (refresh ν W hW i f)) * (∫ v, W v ∂μ) ≤
      ∫ v, W v * ∫ x, (f (update v i x) - f v)^2 ∂ν ∂μ := by
  let hp : ∀ _v : ι → E, 0 < (1 : C(ι → E,ℝ)) _v := fun _ ↦ one_pos
  let g := refresh ν 1 hp i f
  have H := prediction_cost ν W hW μ hμ i f g (refresh_fixed ν 1 hp i f)
  rw [expectation, le_div_iff₀ (partition_pos μ W hW)] at H
  let d := replaceAt i f - (⟨fun p : (ι → E) × E ↦ f p.1, by fun_prop⟩ : C((ι → E) × E,ℝ))
  have hi : Integrable (fun v ↦ W v * ∫ x, (f (update v i x) - f v)^2 ∂ν) μ :=
    integrable_continuous_fun μ (W.continuous.mul (marginal ν (d ^ 2)).continuous)
  refine H.trans (integral_mono (integrable_continuous_fun _ (by fun_prop)) hi fun v ↦
    mul_le_mul_of_nonneg_left ?_ (hW v).le)
  have h := covariance_self_nonneg ν 1 (d.curry v) (fun _ ↦ one_pos)
  simp only [covariance, expectation, ContinuousMap.one_apply, one_mul, integral_const,
    probReal_univ, one_smul, div_one, ContinuousMap.mul_apply, sub_nonneg] at h
  have he : ∫ x, d.curry v x ∂ν = g v - f v := by
    change (∫ x, (replaceAt i f).curry v x - f v ∂ν) = _
    rw [integral_sub (integrable_continuous_fun _ (by fun_prop)) (integrable_const _),
      integral_const, probReal_univ, one_smul]
    congr 1
    change _ = (∫ x, 1 * (replaceAt i f).curry v x ∂ν) / ∫ _ : E, (1:ℝ) ∂ν
    simp
  rw [he, ← sq, show (g v - f v)^2 = (f v - g v)^2 by ring] at h
  change (f v - g v)^2 ≤ _
  simpa only [sq] using! h

end Mettapedia.QuantumTheory.YangMills.CompactHeatBath
