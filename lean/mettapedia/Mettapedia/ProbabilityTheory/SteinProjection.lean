import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance

/-!
# Recovering a Gaussian characteristic function from a projected score

Approximate integration by parts can hold on a smaller space of scores
than the space of random variables being tested. A second moment budget
controls the component orthogonal to the scores. The estimates allow
a degenerate Gaussian and use no inverse covariance.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Complex
open scoped NNReal

namespace Mettapedia.ProbabilityTheory.SteinProjection

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Pull the complex exponential back to the original probability space. -/
def wave (X : Ω → ℝ) (t : ℝ) (ω : Ω) : ℂ :=
  Complex.exp (↑(t * X ω) * I)

omit [MeasurableSpace Ω] in
@[simp] theorem norm_wave (X : Ω → ℝ) (t : ℝ) (ω : Ω) : ‖wave X t ω‖ = 1 :=
  norm_exp_ofReal_mul_I _

/-- Characteristic function with one integrable insertion. -/
def marked (μ : Measure Ω) (X Y : Ω → ℝ) (t : ℝ) : ℂ :=
  ∫ ω, (Y ω : ℂ) * wave X t ω ∂μ

omit [IsProbabilityMeasure μ] in
private theorem meas_wave {X : Ω → ℝ} (h : Integrable X μ) (t : ℝ) :
    AEStronglyMeasurable (wave X t) μ :=
  (show Continuous (fun x : ℝ => Complex.exp (↑(t * x) * I)) by fun_prop).comp_aestronglyMeasurable
    h.aestronglyMeasurable

omit [IsProbabilityMeasure μ] in
private theorem int_mark {X Y : Ω → ℝ} (h : Integrable X μ) (g : Integrable Y μ) (t : ℝ) :
    Integrable (fun ω => (Y ω : ℂ) * wave X t ω) μ :=
  g.ofReal.mul_bdd (c := 1) (meas_wave h t) (Eventually.of_forall fun _ => (norm_wave ..).le)

theorem deriv_wave {X : Ω → ℝ} (h : Integrable X μ) (t : ℝ) :
    HasDerivAt (fun s => ∫ ω, wave X s ω ∂μ) (I * marked μ X X t) t := by
  let G (s : ℝ) (ω : Ω) := I * ((X ω : ℂ) * wave X s ω)
  have he (ω : Ω) (s : ℝ) : HasDerivAt (fun x => wave X x ω) (G s ω) s := by
    have hg := ((((hasDerivAt_id' s).mul_const (X ω)).ofReal_comp).mul_const I).cexp
    change HasDerivAt (fun x : ℝ => Complex.exp (↑(x * X ω) * I)) _ _
    convert hg using 1
    simp [G, wave]
    ring
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := wave X) (F' := G) (bound := fun ω => ‖X ω‖) (x₀ := t) (s := Set.univ)
    univ_mem (Eventually.of_forall (meas_wave h))
    (Integrable.of_bound (meas_wave h t) 1 (Eventually.of_forall fun _ => (norm_wave ..).le))
    (((int_mark h h t).const_mul I).aestronglyMeasurable)
    (Eventually.of_forall fun ω s _ => by simp [G])
    h.norm (Eventually.of_forall fun ω s _ => he ω s)
  simpa only [G, integral_const_mul, marked] using hh.2

private theorem norm_mark_sub {X Y Z : Ω → ℝ} (hx : Integrable X μ)
    (hy : MemLp Y 2 μ) (hz : MemLp Z 2 μ) (t : ℝ) :
    ‖marked μ X Y t - marked μ X Z t‖ ≤
      Real.sqrt (∫ ω, (Y ω - Z ω)^2 ∂μ) := by
  have hv := variance_nonneg (fun ω => ‖(Y - Z) ω‖) μ
  rw [variance_eq_sub (hy.sub hz).norm] at hv
  simp only [Pi.pow_apply, Pi.sub_apply, Real.norm_eq_abs, sq_abs] at hv
  unfold marked
  rw [← integral_sub (int_mark hx (hy.integrable (by norm_num)) t)
    (int_mark hx (hz.integrable (by norm_num)) t)]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [← sub_mul, ← ofReal_sub, norm_mul, norm_wave, mul_one, norm_real, Real.norm_eq_abs]
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans
    (Real.sqrt_le_sqrt (sub_nonneg.mp hv)))


/-- Integrating the first-order Stein equation along the segment from zero to one. -/
theorem wave_bound {X : Ω → ℝ} (hx : Integrable X μ) {q ε : ℝ} (hq : 0 ≤ q)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖marked μ X X t - I * ↑(q*t) * (∫ ω, wave X t ω ∂μ)‖ ≤ ε) :
    ‖(∫ ω, wave X 1 ω ∂μ) - ↑(Real.exp (-q/2))‖ ≤ ε := by
  let a (t : ℝ) := q * (t^2 - 1) / 2
  let b (t : ℝ) : ℂ := ↑(Real.exp (a t))
  let φ (t : ℝ) := ∫ ω, wave X t ω ∂μ
  let F (t : ℝ) := b t * φ t
  let G (t : ℝ) := b t * I * (marked μ X X t - I * ↑(q*t) * φ t)
  have hd (t : ℝ) (_ : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivWithinAt F (G t) (Set.Icc 0 1) t := by
    have ha : HasDerivAt a (q*t) t := by
      unfold a
      convert! (((((hasDerivAt_id' t).pow 2).sub_const 1).const_mul q).div_const 2) using 1
      ring
    have hb : HasDerivAt b (b t * ↑(q*t)) t := by
      simpa only [b, ofReal_mul] using ha.exp.ofReal_comp
    apply HasDerivAt.hasDerivWithinAt
    have hf : HasDerivAt F (b t * ↑(q*t) * φ t + b t * (I * marked μ X X t)) t :=
      hb.mul (deriv_wave hx t)
    convert! hf using 1
    unfold G
    linear_combination -(b t * ↑(q*t) * φ t) * Complex.I_sq
  have he (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) : ‖G t‖ ≤ ε := by
    have ha : a t ≤ 0 := by
      have hh : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hq (sub_nonpos.mpr hh)) (by norm_num)
    have hb : ‖b t * I‖ ≤ 1 := by
      simpa [b, abs_of_pos (Real.exp_pos _)] using Real.exp_le_one_iff.mpr ha
    unfold G
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans (h t ⟨ht.1, ht.2.le⟩)
  have hf := norm_image_sub_le_of_norm_deriv_le_segment_01' hd he
  have h0 : φ 0 = 1 := by simp [φ, wave]
  have hb : b 0 = ↑(Real.exp (-q/2)) := by simp [b, a]
  have hc : b 1 = 1 := by simp [b, a]
  simpa only [F, h0, hb, hc, mul_one, one_mul] using hf


variable {ι : Type*} [Fintype ι]

/-- Linear statistic for the characteristic function. -/
def test (u : ι → ℝ) (Y : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i, u i * Y i ω

omit [IsProbabilityMeasure μ] in
theorem memLp_test {Y : ι → Ω → ℝ} (h : ∀ i, MemLp (Y i) 2 μ) (u : ι → ℝ) :
    MemLp (test u Y) 2 μ :=
  memLp_finsetSum (f := fun i ω => u i * Y i ω) Finset.univ fun i _ =>
    (h i).const_mul (u i)

private theorem marked_test {Y : ι → Ω → ℝ} (h : ∀ i, MemLp (Y i) 2 μ) (u : ι → ℝ)
    {X : Ω → ℝ} (hx : Integrable X μ) (t : ℝ) :
    marked μ X (test u Y) t = ∑ i, (u i : ℂ) * marked μ X (Y i) t := by
  simp only [marked, test, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun i _ =>
    (int_mark hx ((h i).integrable (by norm_num)) t).const_mul (u i : ℂ))]
  simp only [integral_const_mul]

omit [IsProbabilityMeasure μ] in
private theorem mean_square_sub {Y S : Ω → ℝ} (hy : MemLp Y 2 μ) (hs : MemLp S 2 μ) :
    (∫ ω, (Y ω - S ω)^2 ∂μ) =
      (∫ ω, Y ω ^ 2 ∂μ) + (∫ ω, S ω ^ 2 ∂μ) - 2 * ∫ ω, S ω * Y ω ∂μ := by
  have hm : Integrable (fun ω => S ω * Y ω) μ := hs.integrable_mul hy
  rw [← integral_const_mul, ← integral_add hy.integrable_sq hs.integrable_sq,
    ← integral_sub (show Integrable (fun ω => Y ω ^ 2 + S ω ^ 2) μ from
      hy.integrable_sq.add hs.integrable_sq) (hm.const_mul 2)]
  apply integral_congr_ae
  filter_upwards with ω
  ring

/-- A trace bound for the unobserved part and a family of integration by
parts estimates suffice for a Gaussian characteristic function estimate.
Here `q i` is the covariance predicted for coordinate `i` against the test. -/
theorem projection_bound {Y S : ι → Ω → ℝ}
    (hy : ∀ i, MemLp (Y i) 2 μ) (hs : ∀ i, MemLp (S i) 2 μ)
    (u q ε : ι → ℝ) {δ : ℝ}
    (hq : 0 ≤ ∑ i, u i * q i)
    (htrace : ∑ i, ((∫ ω, Y i ω ^ 2 ∂μ) + (∫ ω, S i ω ^ 2 ∂μ) -
      2 * ∫ ω, S i ω * Y i ω ∂μ) ≤ δ)
    (hscore : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖marked μ (test u Y) (S i) t -
        I * ↑(q i*t) * (∫ ω, wave (test u Y) t ω ∂μ)‖ ≤ ε i) :
    ‖(∫ ω, wave (test u Y) 1 ω ∂μ) - ↑(Real.exp (-(∑ i, u i * q i)/2))‖ ≤
      Real.sqrt (∑ i, u i ^ 2) * Real.sqrt δ + ∑ i, |u i| * ε i := by
  have hx := (memLp_test hy u).integrable (by norm_num)
  apply wave_bound hx hq
  intro t ht
  let X := test u Y
  let P := ∫ ω, wave X t ω ∂μ
  let d (i : ι) := (∫ ω, (Y i ω - S i ω)^2 ∂μ)
  have hd : ∑ i, d i ≤ δ := by
    simpa only [d, fun i => mean_square_sub (hy i) (hs i)] using htrace
  have hfirst : ‖marked μ X X t - marked μ X (test u S) t‖ ≤
      Real.sqrt (∑ i, u i ^ 2) * Real.sqrt δ := by
    rw [marked_test hy u hx, marked_test hs u hx, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i, |u i| * Real.sqrt (d i) := by
        apply Finset.sum_le_sum
        intro i _
        rw [← mul_sub, norm_mul, norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_mark_sub hx (hy i) (hs i) t) (abs_nonneg _)
      _ ≤ Real.sqrt (∑ i, |u i| ^ 2) * Real.sqrt (∑ i, Real.sqrt (d i) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ _ := by
        have hnn (i) : 0 ≤ d i := integral_nonneg (fun _ => sq_nonneg _)
        simp only [sq_abs, fun i => Real.sq_sqrt (hnn i)]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd) (Real.sqrt_nonneg _)
  have htri := dist_triangle (marked μ X X t) (marked μ X (test u S) t)
    (I * ↑((∑ i, u i * q i)*t) * P)
  simp only [dist_eq_norm] at htri
  refine htri.trans (add_le_add hfirst ?_)
  rw [marked_test hs u hx]
  have he : I * ↑((∑ i, u i * q i)*t) * P =
      ∑ i, (u i : ℂ) * (I * ↑(q i*t) * P) := by
    simp only [ofReal_mul, ofReal_sum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change ‖_ - I * ↑((∑ i, u i * q i)*t) * P‖ ≤ _
  rw [he, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [← mul_sub, norm_mul, norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hscore i t ht) (abs_nonneg _)


/-- Saturation of the total second moment suffices for exact identification
of the law of each statistic. The score identities are needed only along
the chosen direction, with no density assumption on the random vector. -/
theorem law_of_saturation {Y S : ι → Ω → ℝ}
    (hy : ∀ i, MemLp (Y i) 2 μ) (hs : ∀ i, MemLp (S i) 2 μ)
    (u q : ι → ℝ) (v : ℝ≥0)
    (hv : ∑ i, u i * q i = (v : ℝ))
    (htrace : (∑ i, ∫ ω, Y i ω ^ 2 ∂μ) ≤ ∑ i, ∫ ω, S i ω ^ 2 ∂μ)
    (hcov : ∀ i, (∫ ω, S i ω * Y i ω ∂μ) = ∫ ω, S i ω ^ 2 ∂μ)
    (hscore : ∀ i t, marked μ (test u Y) (S i) t =
        I * ↑(q i*t) * (∫ ω, wave (test u Y) t ω ∂μ)) :
    μ.map (test u Y) = gaussianReal 0 v := by
  have hd : ∑ i, ((∫ ω, Y i ω ^ 2 ∂μ) + (∫ ω, S i ω ^ 2 ∂μ) -
      2 * ∫ ω, S i ω * Y i ω ∂μ) ≤ 0 := by
    simp only [hcov, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  apply Measure.ext_of_charFun
  funext t
  let a := fun i => t * u i
  let c := fun i => t * q i
  have hq : ∑ i, a i * c i = t^2 * (v : ℝ) := by
    rw [← hv, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [a, c]
    ring
  have hw (s : ℝ) : wave (test a Y) s = wave (test u Y) (t*s) := by
    have hu (ω : Ω) : test a Y ω = t * test u Y ω := by
      simp only [test, a, Finset.mul_sum, mul_assoc]
    funext ω
    rw [wave, wave, hu]
    congr 3
    ring
  have hb := projection_bound hy hs a c (fun _ => 0)
    (hq.symm ▸ (show 0 ≤ t^2 * (v : ℝ) by positivity)) hd (by
      intro i s _
      have hc : c i * s = q i * (t*s) := by dsimp [c]; ring
      have hm : marked μ (test a Y) (S i) s =
          marked μ (test u Y) (S i) (t*s) := by simp only [marked, hw]
      rw [hm, hscore, hc, hw, sub_self, norm_zero])
  simp only [Real.sqrt_zero, mul_zero, Finset.sum_const_zero, add_zero,
    hq, hw, mul_one] at hb
  rw [charFun_apply_real, integral_map (memLp_test hy u).aemeasurable (by fun_prop),
    charFun_gaussianReal]
  simp only [wave, Complex.ofReal_mul] at hb
  have eq := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))
  rw [eq, Complex.ofReal_exp]
  push_cast
  congr 1
  ring

end Mettapedia.ProbabilityTheory.SteinProjection
