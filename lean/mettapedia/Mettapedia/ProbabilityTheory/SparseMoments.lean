import Mettapedia.ProbabilityTheory.FiniteExponentialSources
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Weighted exponential bounds from simultaneous rare events

The probability of all the marks in a finite set is bounded by the
corresponding power of one parameter. Positive exponential tests then
cost at most what they would cost for independent Bernoulli marks.
Different lists may be coupled arbitrarily.
-/

set_option autoImplicit false
noncomputable section
open Real Finset MeasureTheory
open scoped Classical

namespace Mettapedia.ProbabilityTheory.SparseMoments

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [DecidableEq ι]

theorem expansion (s B : Finset ι) (u : ι → ℝ) :
    exp (∑ i ∈ s ∩ B, u i) =
      ∑ t ∈ s.powerset, if t ⊆ B then ∏ i ∈ t, (exp (u i)-1) else 0 := by
  rw [← sum_filter]
  have he : s.powerset.filter (· ⊆ B) = (s ∩ B).powerset := by
    ext t
    rw [mem_filter,mem_powerset,mem_powerset]
    exact subset_inter_iff.symm
  rw [he, ← prod_one_add]
  simp [Real.exp_sum]

theorem single (s : Finset ι) (B : Ω → Finset ι)
    (u : ι → ℝ) {p : ℝ} (hp : 0 ≤ p) (hu : ∀ i ∈ s, 0 ≤ u i)
    (hm : ∀ t ⊆ s, MeasurableSet {ω | t ⊆ B ω})
    (hb : ∀ t ⊆ s, μ.real {ω | t ⊆ B ω} ≤ p^t.card) :
    Integrable (fun ω => exp (∑ i ∈ s ∩ B ω, u i)) μ ∧
    (∫ ω, exp (∑ i ∈ s ∩ B ω, u i) ∂μ) ≤
      exp (∑ i ∈ s, p * (exp (u i)-1)) := by
  let c (t : Finset ι) := ∏ i ∈ t, (exp (u i)-1)
  let f (t : Finset ι) := Set.indicator {ω | t ⊆ B ω} (fun _ => c t)
  have he : (fun ω => exp (∑ i ∈ s ∩ B ω, u i)) =
      (fun ω => ∑ t ∈ s.powerset, f t ω) := by
    funext ω
    rw [expansion]
    refine sum_congr rfl fun t _ => ?_
    by_cases h : t ⊆ B ω <;> simp [f, c, h]
  have hi (t) (ht : t ∈ s.powerset) : Integrable (f t) μ :=
    (integrable_const _).indicator (hm t (mem_powerset.mp ht))
  rw [he]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  have hn (i) (hi : i ∈ s) : 0 ≤ exp (u i) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (hu i hi))
  calc
    _ ≤ ∑ t ∈ s.powerset, ∏ i ∈ t, (p * (exp (u i)-1)) := by
      refine sum_le_sum fun t ht => ?_
      have hs := mem_powerset.mp ht
      unfold f
      rw [integral_indicator (hm t hs), setIntegral_const, smul_eq_mul,
          prod_mul_distrib, prod_const]
      exact mul_le_mul_of_nonneg_right (hb t hs) (prod_nonneg fun i h => hn i (hs h))
    _ ≤ _ := by
      rw [← prod_one_add, Real.exp_sum]
      exact prod_le_prod₀
        (fun i h => add_nonneg zero_le_one (mul_nonneg hp (hn i h)))
        (fun i _ => by rw [add_comm]; exact add_one_le_exp _)


private lemma tangent (x y : ℝ) : exp y * (x-y) ≤ exp x - exp y := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (x-y)) (exp_nonneg y)
  rw [← exp_add, add_sub_cancel] at h
  linarith

variable {J : Type*}

private lemma convex_sum (s : Finset J) (w g : J → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i ≤ 1) :
    exp (∑ i ∈ s, w i * g i) ≤ 1 + ∑ i ∈ s, w i * (exp (g i)-1) := by
  let y := ∑ i ∈ s, w i * g i
  have h : ∑ i ∈ s, (exp y * (w i*g i) - exp y*y*w i) ≤
      ∑ i ∈ s, (w i * (exp (g i)-1) + w i * (1-exp y)) := by
    refine sum_le_sum fun i hi => ?_
    nlinarith [mul_le_mul_of_nonneg_left (tangent (g i) y) (hw i hi)]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, ← sum_mul] at h
  have hl := mul_le_mul_of_nonneg_left (tangent 0 y) (sub_nonneg.mpr hs)
  rw [Real.exp_zero] at hl
  change exp y * y - _ ≤ _ at h
  change exp y ≤ _
  nlinarith

theorem weighted (s : Finset J) (w cost : J → ℝ) (f : J → Ω → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i ≤ 1)
    (hi : ∀ i ∈ s, Integrable (fun ω => exp (f i ω)) μ)
    (hm : ∀ i ∈ s, (∫ ω, exp (f i ω) ∂μ) ≤ exp (cost i)) :
    Integrable (fun ω => exp (∑ i ∈ s, w i * f i ω)) μ ∧
    (∫ ω, exp (∑ i ∈ s, w i * f i ω) ∂μ) ≤ exp (∑ i ∈ s, w i * cost i) := by
  let C := ∑ i ∈ s, w i * cost i
  let F (i : J) (ω : Ω) := w i * (exp (f i ω - cost i)-1)
  have he (i) (h : i ∈ s) : Integrable (F i) μ ∧ (∫ ω, F i ω ∂μ) ≤ 0 := by
    have hu := (hi i h).div_const (exp (cost i))
    unfold F
    simp_rw [Real.exp_sub]
    refine ⟨(hu.sub (integrable_const _)).const_mul _,?_⟩
    rw [integral_const_mul, integral_sub hu (integrable_const _), integral_const,
      integral_div, probReal_univ, one_smul]
    exact mul_nonpos_of_nonneg_of_nonpos (hw i h) (sub_nonpos.mpr
      ((div_le_one (exp_pos _)).mpr (hm i h)))
  let R (ω : Ω) := exp C * (1 + ∑ i ∈ s, F i ω)
  have hsum := integrable_finsetSum s fun i h => (he i h).1
  have hR : Integrable R μ := ((integrable_const _).add hsum).const_mul _
  have hx (ω) : exp (∑ i ∈ s, w i * f i ω) ≤ R ω := by
    have h := convex_sum s w (fun i => f i ω - cost i) hw hs
    simp_rw [mul_sub (w _) (f _ _) (cost _),sum_sub_distrib] at h
    rw [Real.exp_sub, div_le_iff₀ (exp_pos _), mul_comm] at h
    exact h
  have hF (i) (hi' : i ∈ s) : AEStronglyMeasurable (f i) μ := by
    have h := (hi i hi').aestronglyMeasurable.aemeasurable.log.aestronglyMeasurable
    simpa [Function.comp_def] using h
  have hI : Integrable (fun ω => exp (∑ i ∈ s, w i * f i ω)) μ := by
    refine hR.mono' ?_ (ae_of_all _ fun ω => ?_)
    · exact (Finset.aestronglyMeasurable_fun_sum s
        (fun i hi' => (hF i hi').const_mul (w i))).aemeasurable.exp.aestronglyMeasurable
    · simpa only [Real.norm_eq_abs, abs_of_pos (exp_pos _)] using hx ω
  refine ⟨hI,(integral_mono hI hR hx).trans ?_⟩
  unfold R
  rw [integral_const_mul, integral_add (integrable_const _) hsum, integral_const, probReal_univ,
      one_smul, integral_finsetSum _ (fun i h => (he i h).1)]
  exact mul_le_of_le_one_right (exp_nonneg _) (by
    linarith [sum_nonpos (s := s) (fun i h => (he i h).2)])


private lemma small {u d r : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ d) (hd' : d ≤ 1) (hm : u ≤ d*r) :
    exp u - 1 ≤ u * (1 + d * exp r) := by
  have he : exp (d*r) ≤ 1 + d * exp r := by
    have := convex_sum ({()} : Finset Unit) (fun _ => d) (fun _ => r)
      (fun _ _ => hd) (by simpa using hd')
    rw [sum_singleton,sum_singleton] at this
    linarith
  have ht := tangent 0 u
  rw [Real.exp_zero] at ht
  exact le_trans (by linarith : exp u-1 ≤ u * exp u)
    (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hm).trans he) hu)

/-- Each list needs only its own pattern bound. The fractions allocate
the common exponential tilt among lists without independence across lists. -/
theorem layers (s : Finset J) (E : J → Finset ι) (B : J → Ω → Finset ι)
    (v : J → ι → ℝ) (w d : J → ℝ) {p r : ℝ} (hp : 0 ≤ p)
    (hw : ∀ j ∈ s, 0 < w j) (hs : ∑ j ∈ s, w j ≤ 1)
    (hd : ∀ j ∈ s, 0 ≤ d j) (hd' : ∀ j ∈ s, d j ≤ 1)
    (hv : ∀ j ∈ s, ∀ i ∈ E j, 0 ≤ v j i)
    (ht : ∀ j ∈ s, ∀ i ∈ E j, v j i ≤ w j * (d j*r))
    (hm : ∀ j ∈ s, ∀ t ⊆ E j, MeasurableSet {ω | t ⊆ B j ω})
    (hb : ∀ j ∈ s, ∀ t ⊆ E j, μ.real {ω | t ⊆ B j ω} ≤ p^t.card) :
    Integrable (fun ω => exp (∑ j ∈ s, ∑ i ∈ E j ∩ B j ω, v j i)) μ ∧
    (∫ ω, exp (∑ j ∈ s, ∑ i ∈ E j ∩ B j ω, v j i) ∂μ) ≤
      exp (∑ j ∈ s, (p * (1 + d j * exp r)) * ∑ i ∈ E j, v j i) := by
  let u (j : J) (i : ι) := v j i / w j
  let f (j : J) (ω : Ω) := ∑ i ∈ E j ∩ B j ω, u j i
  let c (j : J) := ∑ i ∈ E j, p * (exp (u j i)-1)
  have hn (j) (hj : j ∈ s) (i) (hi : i ∈ E j) : 0 ≤ u j i :=
    div_nonneg (hv j hj i hi) (hw j hj).le
  have h (j) (hj : j ∈ s) := single (E j) (B j) (u j) hp (hn j hj) (hm j hj) (hb j hj)
  have h' := weighted s w c f (fun j hj => (hw j hj).le) hs
    (fun j hj => (h j hj).1) (fun j hj => (h j hj).2)
  have he (ω) : (∑ j ∈ s, w j * f j ω) = ∑ j ∈ s, ∑ i ∈ E j ∩ B j ω, v j i := by
    refine sum_congr rfl fun j hj => ?_
    unfold f u
    rw [← sum_div, mul_div_cancel₀ _ (hw j hj).ne']
  simp_rw [he] at h'
  refine ⟨h'.1,h'.2.trans (Real.exp_le_exp.mpr ?_)⟩
  refine sum_le_sum fun j hj => ?_
  unfold c
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have h₀ : u j i ≤ d j * r := by
    unfold u
    rw [div_le_iff₀ (hw j hj), mul_comm]
    exact ht j hj i hi
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (small (hn j hj i hi) (hd j hj) (hd' j hj) h₀) hp) (hw j hj).le).trans_eq ?_
  unfold u
  have hw' := (hw j hj).ne'
  field_simp


private lemma halving (N : ℕ) :
    (∑ k ∈ range N, (1/2:ℝ)^k) + 2 * (1/2:ℝ)^N = 2 := by
  induction N with
  | zero => norm_num
  | succ N ih => rw [sum_range_succ, pow_succ]; linarith

private lemma grow {a : ℝ} (ha : 2 ≤ a) (m : ℕ) :
    ∑ k ∈ range (m+1), a^k ≤ 2*a^m := by
  have ha' : 0 ≤ a := by linarith
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ,pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left ha (pow_nonneg ha' m)]

private lemma shrink {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 21/10) (N : ℕ) :
    ∑ k ∈ range N, (a/3)^k ≤ 4 := by
  suffices (∑ k ∈ range N, (a/3)^k) + 4*(a/3)^N ≤ 4 by
    linarith [pow_nonneg (by positivity : 0 ≤ a/3) N]
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ,pow_succ]
    have hz := pow_nonneg (by positivity : 0 ≤ a/3) N
    linarith [mul_le_mul_of_nonneg_right ha' (pow_nonneg (by positivity : 0 ≤ a/3) N)]

private lemma price {a W p r : ℝ} (ha : 2 ≤ a) (ha' : a ≤ 21/10)
    (hw : 0 ≤ W) (hp : 0 ≤ p) (m : ℕ) :
    ∑ k ∈ range (m+1), (p*(1+(1/3:ℝ)^k * exp r))*(W*a^k) ≤
      4*W*(p*a^m+p*exp r) := by
  have hn : 0 ≤ a := by linarith
  calc
    _ = ∑ k ∈ range (m+1), ((p*W)*a^k + (p*exp r*W)*(a/3)^k) := by
      refine sum_congr rfl fun k _ => ?_
      rw [div_pow, div_pow, one_pow]
      ring
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      have h := mul_le_mul_of_nonneg_left (grow ha m) (by positivity : 0 ≤ p*W)
      have h' := mul_le_mul_of_nonneg_left (shrink hn ha' (m+1)) (by positivity : 0 ≤ p*exp r*W)
      linarith [show 0 ≤ p*W*a^m by positivity]

variable {κ : Type*}

/-- An individual weight decays by six per level while the sum of
weights may grow by slightly more than two. Taking p = exp (-2*r)
makes the second contribution inside the final parentheses sqrt p. -/
theorem geometric (m : ℕ) (R : Finset κ) (hn : R.Nonempty)
    (E : ℕ × κ → Finset ι) (B : ℕ × κ → Ω → Finset ι)
    (v : ℕ × κ → ι → ℝ) {a W p r : ℝ}
    (ha : 2 ≤ a) (ha' : a ≤ 21/10) (hp : 0 ≤ p) (hW : 0 ≤ W)
    (hv : ∀ j ∈ range (m+1) ×ˢ R, ∀ i ∈ E j, 0 ≤ v j i)
    (ht : ∀ j ∈ range (m+1) ×ˢ R, ∀ i ∈ E j,
             v j i ≤ r / (2 * R.card) * (1/6:ℝ)^j.1)
    (hs : ∀ j ∈ range (m+1) ×ˢ R, ∑ i ∈ E j, v j i ≤ W * a^j.1)
    (hm : ∀ j ∈ range (m+1) ×ˢ R, ∀ t ⊆ E j, MeasurableSet {ω | t ⊆ B j ω})
    (hb : ∀ j ∈ range (m+1) ×ˢ R, ∀ t ⊆ E j, μ.real {ω | t ⊆ B j ω} ≤ p^t.card) :
    Integrable (fun ω => exp (∑ j ∈ range (m+1) ×ˢ R, ∑ i ∈ E j ∩ B j ω, v j i)) μ ∧
    (∫ ω, exp (∑ j ∈ range (m+1) ×ˢ R, ∑ i ∈ E j ∩ B j ω, v j i) ∂μ) ≤
      exp (4*R.card*W*(p*a^m+p*exp r)) := by
  let s := range (m+1) ×ˢ R
  let w (j : ℕ × κ) := (1/2:ℝ)^j.1 / (2*R.card)
  let d (j : ℕ × κ) := (1/3:ℝ)^j.1
  have hn' : 0 < (R.card:ℝ) := by exact_mod_cast card_pos.mpr hn
  have hw (j) (_ : j ∈ s) : 0 < w j := by unfold w; positivity
  have hc : ∑ j ∈ s, w j ≤ 1 := by
    unfold s w
    rw [sum_product]
    simp only [sum_const,nsmul_eq_mul,← mul_sum,← sum_div]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have hh := halving (m+1)
    have h : (∑ k ∈ range (m+1), (1/2:ℝ)^k) ≤ 2 := by
      linarith [show 0 ≤ (1/2:ℝ)^(m+1) by positivity]
    linarith [mul_le_mul_of_nonneg_left h hn'.le]
  have hu (j) (hj : j ∈ s) (i) (hi : i ∈ E j) : v j i ≤ w j * (d j*r) := by
    refine (ht j hj i hi).trans_eq ?_
    unfold w d
    rw [show (1/6:ℝ) = 1/2*(1/3) by norm_num, mul_pow]
    ring
  have h := layers s E B v w d hp hw hc (fun j _ => by unfold d; positivity)
    (fun j _ => pow_le_one₀ (by norm_num) (by norm_num)) hv hu hm hb
  refine ⟨h.1,h.2.trans (exp_le_exp.mpr ?_)⟩
  apply le_trans (b := ∑ j ∈ s, (p*(1+d j*exp r))*(W*a^j.1))
  · exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hs j hj) (by unfold d; positivity)
  unfold s d
  rw [sum_product]
  simp only [sum_const,nsmul_eq_mul,← mul_sum]
  exact (mul_le_mul_of_nonneg_left (price ha ha' hW hp m) hn'.le).trans_eq (by ring)


/-- If every one of N failures forces a payment d in the total weight,
the same simultaneous probability bound is recovered. -/
theorem threshold (m N : ℕ) (R : Finset κ) (hn : R.Nonempty)
    (E : ℕ × κ → Finset ι) (B : ℕ × κ → Ω → Finset ι)
    (v : ℕ × κ → ι → ℝ) (F : Set Ω)
    {a W d r : ℝ} (ha : 2 ≤ a) (ha' : a ≤ 21/10) (hW : 0 ≤ W) (hd : 0 < d) (hr : 0 < r)
    (hv : ∀ j ∈ range (m+1) ×ˢ R, ∀ i ∈ E j, 0 ≤ v j i)
    (ht : ∀ j ∈ range (m+1) ×ˢ R, ∀ i ∈ E j,
             v j i ≤ d / (8 * R.card) * (1/6:ℝ)^j.1)
    (hs : ∀ j ∈ range (m+1) ×ˢ R, ∑ i ∈ E j, v j i ≤ W * N * a^j.1)
    (hm : ∀ j ∈ range (m+1) ×ˢ R, ∀ t ⊆ E j, MeasurableSet {ω | t ⊆ B j ω})
    (hb : ∀ j ∈ range (m+1) ×ˢ R, ∀ t ⊆ E j,
        μ.real {ω | t ⊆ B j ω} ≤ (exp (-2*r))^t.card)
    (hc : 8*R.card*W*(exp (-2*r)*a^m + exp (-r)) ≤ d)
    (hf : ∀ ω ∈ F, d*N ≤ ∑ j ∈ range (m+1) ×ˢ R, ∑ i ∈ E j ∩ B j ω, v j i) :
    μ.real F ≤ (exp (-2*r))^N := by
  let c := 4*r/d
  have hc' : 0 < c := by unfold c; positivity
  have hn' : 0 < (R.card:ℝ) := by exact_mod_cast card_pos.mpr hn
  let u (j : ℕ × κ) (i : ι) := c * v j i
  let s := range (m+1) ×ˢ R
  have hu (j) (hj : j ∈ s) (i) (hi : i ∈ E j) :
      u j i ≤ r / (2 * R.card) * (1/6:ℝ)^j.1 := by
    refine (mul_le_mul_of_nonneg_left (ht j hj i hi) hc'.le).trans_eq ?_
    unfold c
    field_simp
    ring
  have hv' (j) (hj : j ∈ s) : ∑ i ∈ E j, u j i ≤ c * (W * N) * a^j.1 := by
    unfold u
    rw [← mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hs j hj) hc'.le
  obtain ⟨hi,h⟩ := geometric m R hn E B u ha ha' (exp_nonneg _) (by positivity)
    (fun j hj i hi => mul_nonneg hc'.le (hv j hj i hi)) hu hv' hm hb
  have H := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => exp_nonneg _) hi (exp (4*r*N))
  rw [← Real.exp_nat_mul, ← mul_le_mul_iff_right₀ (exp_pos (4*r*N)), ← exp_add]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (exp_nonneg _))
    (H.trans (h.trans (Real.exp_le_exp.mpr ?_)))
  · intro ω hω
    apply Real.exp_le_exp.mpr
    simp only [u, ← mul_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hf ω hω) hc'.le)
    unfold c
    exact le_of_eq (by field_simp)
  · rw [← exp_add, show -2*r+r=-r by ring]
    have h' := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2*(N:ℝ))
    unfold c
    field_simp
    rw [show -(r*2) = -2*r by ring]
    linarith only [h']

end Mettapedia.ProbabilityTheory.SparseMoments
