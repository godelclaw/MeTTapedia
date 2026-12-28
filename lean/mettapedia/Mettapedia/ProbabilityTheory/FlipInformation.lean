import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Information carried by predictions of local signs

A local change of variables exchanges a correct prediction with an error.
It fixes the status of all other tests and its density ratio has a known
upper bound in the reference law. An exponential test then gives a lower
bound on the information needed to predict many signs. The predictions can
abstain, and can use a randomized report with an arbitrary measurable range.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace Mettapedia.ProbabilityTheory.FlipInformation

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- A normalized exponential test, including the case of infinite divergence. -/
theorem exponential_test (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : Ω → ℝ} (hf : Integrable f P) (he : Integrable (fun x => Real.exp (f x)) Q)
    (ht : (∫ x, Real.exp (f x) ∂Q) ≤ 1) :
    ENNReal.ofReal (∫ x, f x ∂P) ≤ klDiv P Q := by
  by_cases h : klDiv P Q = ∞
  · rw [h]
    exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal h]
  obtain ⟨hac, hi⟩ := klDiv_ne_top_iff.mp h
  let Z := ∫ x, Real.exp (f x) ∂Q
  have hz : 0 < Z := integral_exp_pos he
  let : IsProbabilityMeasure (Q.tilted f) := isProbabilityMeasure_tilted he
  have ha : P ≪ Q.tilted f := hac.trans (absolutelyContinuous_tilted he)
  have heq : llr P (Q.tilted f) =ᵐ[P] fun x => llr P Q x + Real.log Z - f x := by
    filter_upwards [hac.ae_le (toReal_rnDeriv_tilted_right P Q he), Measure.rnDeriv_pos hac,
      hac.ae_le (Measure.rnDeriv_ne_top P Q)] with x hx h1 h2
    have hu := ENNReal.toReal_pos h1.ne' h2
    change (P.rnDeriv (Q.tilted f) x).toReal = Real.exp (-f x) * Z *
      (P.rnDeriv Q x).toReal at hx
    dsimp only [llr]
    rw [hx, Real.log_mul (mul_pos (Real.exp_pos _) hz).ne' hu.ne',
      Real.log_mul (Real.exp_pos _).ne' hz.ne', Real.log_exp]
    ring
  have hn := ENNReal.toReal_nonneg (a := klDiv P (Q.tilted f))
  have hs : Integrable (fun x => llr P Q x + Real.log Z) P := hi.add (integrable_const _)
  rw [toReal_klDiv_of_measure_eq ha (by simp), integral_congr_ae heq,
    integral_sub hs hf, integral_add hi (integrable_const (Real.log Z)),
    integral_const, probReal_univ, one_smul] at hn
  rw [toReal_klDiv_of_measure_eq hac (by simp)]
  linarith only [hn, Real.log_nonpos hz.le ht]

private def score (p : ℝ) (A B : Set Ω) (x : Ω) : ℝ :=
  (p / 2) * A.indicator 1 x - B.indicator 1 x

omit [MeasurableSpace Ω] in
private lemma exp_bound {A B : Set Ω} (h : B ⊆ A) (p : ℝ) (x : Ω) :
    Real.exp (score p A B x) ≤ 1 + Real.exp (p / 2) / 2 *
      (p * A.indicator 1 x - B.indicator 1 x) := by
  have hp := Real.exp_pos (p / 2)
  have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(p / 2))) hp.le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
  by_cases hb : x ∈ B
  · have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1)
      (Real.exp_pos (p / 2 - 1)).le
    rw [← Real.exp_add, sub_add_cancel] at h2
    simp only [score, Set.indicator_of_mem hb, Set.indicator_of_mem (h hb),
      Pi.one_apply, mul_one]
    linarith only [h1,h2]
  by_cases ha : x ∈ A
  · simp only [score, Set.indicator_of_mem ha, Set.indicator_of_notMem hb, Pi.one_apply,
      mul_one, sub_zero]
    linarith only [h1]
  simp [score, ha, hb]

/- On the active set a prediction either fails or fails after the change
of variables. No joint invariance or independence of the trials is required. -/
private lemma remove {Q : Measure Ω} [IsProbabilityMeasure Q] {A B : Set Ω}
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hsub : B ⊆ A)
    {τ : Ω → Ω} (hm : Measurable τ) (hcover : ∀ x ∈ A, x ∈ B ∨ τ x ∈ B)
    {R p : ℝ} (hr : 0 ≤ R) (hp : 0 ≤ p) (hpr : p * (1 + R) ≤ 1)
    (hmap : Q.map τ ≤ ENNReal.ofReal R • Q)
    {f : Ω → ℝ} (hf : Measurable f) (hi : Integrable f Q) (hn : ∀ x, 0 ≤ f x)
    (he : ∀ x, f (τ x) = f x)
    (hint : Integrable (fun x => f x * Real.exp (score p A B x)) Q) :
    (∫ x, f x * Real.exp (score p A B x) ∂Q) ≤ ∫ x, f x ∂Q := by
  have hia := hi.indicator ha
  have hib := hi.indicator hb
  have hmB : (∫ x, B.indicator f (τ x) ∂Q) ≤ R * ∫ x, B.indicator f x ∂Q := by
    rw [← integral_map hm.aemeasurable (hf.indicator hb).aestronglyMeasurable]
    apply (integral_mono_measure hmap (Filter.Eventually.of_forall
      (fun x => Set.indicator_nonneg (fun y _ => hn y) x))
      (hib.smul_measure ENNReal.ofReal_ne_top)).trans
    rw [integral_smul_measure, ENNReal.toReal_ofReal hr, smul_eq_mul]
  have hcov : (∫ x, A.indicator f x ∂Q) ≤ (1 + R) * ∫ x, B.indicator f x ∂Q := by
    have hc : Integrable (fun x => B.indicator f (τ x)) Q :=
      (integrable_map_measure (hf.indicator hb).aestronglyMeasurable hm.aemeasurable).mp
        ((hib.smul_measure ENNReal.ofReal_ne_top).mono_measure hmap)
    refine (integral_mono hia (hib.add hc) ?_).trans ?_
    · intro x
      simp only [Pi.add_apply, Set.indicator, he]
      by_cases hx : x ∈ A
      · rcases hcover x hx with hx' | hx' <;> split_ifs <;> linarith [hn x]
      split_ifs <;> linarith [hn x]
    · simp only [Pi.add_apply]
      rw [integral_add hib hc, add_mul, one_mul]
      exact add_le_add le_rfl hmB
  have hcost : p * (∫ x, A.indicator f x ∂Q) ≤ ∫ x, B.indicator f x ∂Q := by
    refine (mul_le_mul_of_nonneg_left hcov hp).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left
      (integral_nonneg (Set.indicator_nonneg fun x _ => hn x)) hpr
  let c := Real.exp (p / 2) / 2
  have hc : 0 ≤ c := by unfold c; positivity
  have hx : Integrable (fun x => p * A.indicator f x - B.indicator f x) Q :=
    (hia.const_mul _).sub hib
  have hy : Integrable (fun x => f x + c * (p * A.indicator f x - B.indicator f x)) Q :=
    hi.add (hx.const_mul _)
  refine (integral_mono hint hy ?_).trans ?_
  · intro x
    have hh := mul_le_mul_of_nonneg_left (exp_bound hsub p x) (hn x)
    refine hh.trans (le_of_eq ?_)
    simp only [c, Set.indicator, Pi.one_apply]
    split_ifs <;> ring
  · rw [integral_add hi (hx.const_mul c), integral_const_mul, integral_sub (hia.const_mul p) hib,
      integral_const_mul]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr hcost))


/-- Information price of a finite family of predictions. The active sets may
depend on the report. Test i can change the ith outcome arbitrarily if it was
already an error or inactive. Only the reference law needs a change of variables. -/
theorem prediction (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (s : Finset ι) (A B : ι → Set Ω) (τ : ι → Ω → Ω) (R p : ι → ℝ)
    (ha : ∀ i, MeasurableSet (A i)) (hb : ∀ i, MeasurableSet (B i))
    (hsub : ∀ i, B i ⊆ A i) (hm : ∀ i, Measurable (τ i))
    (hcover : ∀ i x, x ∈ A i → x ∈ B i ∨ τ i x ∈ B i)
    (hfix : ∀ i j, j ≠ i → ∀ x, (τ i x ∈ A j ↔ x ∈ A j) ∧ (τ i x ∈ B j ↔ x ∈ B j))
    (hr : ∀ i, 0 ≤ R i) (hp : ∀ i, 0 ≤ p i) (hpr : ∀ i, p i * (1 + R i) ≤ 1)
    (hmap : ∀ i, Q.map (τ i) ≤ ENNReal.ofReal (R i) • Q) :
    ENNReal.ofReal (∑ i ∈ s, (p i / 2 * P.real (A i) - P.real (B i))) ≤ klDiv P Q := by
  classical
  let f (i : ι) := score (p i) (A i) (B i)
  have hmf (i : ι) : Measurable (f i) :=
    (measurable_const.mul (measurable_one.indicator (ha i))).sub
      (measurable_one.indicator (hb i))
  have hi (i : ι) : Integrable (f i) P :=
    (((integrable_const (1 : ℝ)).indicator (ha i)).const_mul _).sub
      ((integrable_const (1 : ℝ)).indicator (hb i))
  let F (t : Finset ι) (x : Ω) := Real.exp (∑ i ∈ t, f i x)
  have hM (t) : Measurable (F t) := (t.measurable_fun_sum fun i _ => hmf i).exp
  have hI (t) : Integrable (F t) Q := by
    refine Integrable.of_bound (hM t).aestronglyMeasurable (Real.exp (∑ i ∈ t, p i / 2))
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    apply Finset.sum_le_sum
    intro i _
    simp only [f, score, Set.indicator, Pi.one_apply]
    split_ifs <;> linarith [hp i]
  have hnorm (t : Finset ι) : (∫ x, F t x ∂Q) ≤ 1 := by
    induction t using Finset.induction_on with
    | empty => simp [F]
    | @insert i t hit ih =>
      have he : F (insert i t) = fun x => F t x * Real.exp (score (p i) (A i) (B i) x) := by
        ext x
        unfold F
        rw [Finset.sum_insert hit,
          add_comm, Real.exp_add]
      rw [he]
      refine le_trans (remove (ha i) (hb i) (hsub i) (hm i) (hcover i) (hr i) (hp i) (hpr i)
        (hmap i) (hM t) (hI t) (fun _ => (Real.exp_pos _).le) ?_ (he ▸ hI (insert i t))) ih
      intro x
      apply congrArg Real.exp
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨hu, hv⟩ := hfix i j (fun e => hit (e ▸ hj)) x
      simp only [f, score, Set.indicator, hu, hv, Pi.one_apply]
  have hsum : (∫ x, ∑ i ∈ s, f i x ∂P) =
      ∑ i ∈ s, (p i / 2 * P.real (A i) - P.real (B i)) := by
    rw [integral_finsetSum s fun i _ => hi i]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold f score
    have hInd (E : Set Ω) (h : MeasurableSet E) : Integrable (E.indicator (1 : Ω → ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator h
    rw [integral_sub ((hInd _ (ha i)).const_mul (p i / 2)) (hInd _ (hb i)), integral_const_mul,
      integral_indicator_one (ha i), integral_indicator_one (hb i)]
  rw [← hsum]
  exact exponential_test P Q (integrable_finsetSum _ fun i _ => hi i) (hI s) (hnorm s)


variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]

/-- An information lower bound for predictions from a common report. Only
the law of the readings needs the local flips. The joint law of
readings and report may even be singular. Predictions can be zero. -/
theorem report (P : Measure (W × X)) [IsProbabilityMeasure P] (s : Finset ι)
    (read : ι → X → ℝ) (guess : ι → W → ℝ) (r R p : ι → ℝ) (τ : ι → X → X)
    (hx : ∀ i, Measurable (read i)) (hw : ∀ i, Measurable (guess i))
    (hm : ∀ i, Measurable (τ i))
    (hneg : ∀ i x, read i (τ i x) = -read i x)
    (hfix : ∀ i j, j ≠ i → ∀ x, read j (τ i x) = read j x)
    (hr : ∀ i, 0 ≤ R i) (hp : ∀ i, 0 ≤ p i) (hpr : ∀ i, p i * (1 + R i) ≤ 1)
    (hmap : ∀ i, P.snd.map (τ i) ≤ ENNReal.ofReal (R i) • P.snd) :
    ENNReal.ofReal (∑ i ∈ s,
      (p i / 2 * P.real {z | r i ≤ |guess i z.1 * read i z.2|} -
        P.real {z | guess i z.1 * read i z.2 ≤ -r i})) ≤
        klDiv P (P.fst.prod P.snd) := by
  let f (i : ι) (z : W × X) := guess i z.1 * read i z.2
  have hf (i : ι) : Measurable (f i) :=
    ((hw i).comp measurable_fst).mul ((hx i).comp measurable_snd)
  have hmabs (i : ι) : Measurable (fun z => |f i z|) := by
    simpa only [Real.norm_eq_abs] using (hf i).norm
  refine prediction P (P.fst.prod P.snd) s (fun i => {z | r i ≤ |f i z|})
    (fun i => {z | f i z ≤ -r i}) (fun i => Prod.map id (τ i)) R p
    (fun i => measurableSet_le measurable_const (hmabs i))
    (fun i => measurableSet_le (hf i) measurable_const) ?_
    (fun i => measurable_id.prodMap (hm i)) ?_ ?_ hr hp hpr ?_
  · intro i z h
    change f i z ≤ -r i at h
    exact le_trans (show r i ≤ -f i z by linarith only [h]) (neg_le_abs _)
  · intro i z h
    change r i ≤ |f i z| at h
    rw [le_abs] at h
    change f i z ≤ -r i ∨ f i (Prod.map id (τ i) z) ≤ -r i
    have hu : f i (Prod.map id (τ i) z) = - f i z := by simp [f, hneg]
    rw [hu]
    rcases h with h | h
    · exact Or.inr (neg_le_neg h)
    · exact Or.inl (by linarith only [h])
  · intro i j h z
    simp [f, hfix i j h]
  · intro i
    rw [← Measure.map_prod_map P.fst P.snd measurable_id (hm i), Measure.map_id,
      ← Measure.prod_smul_right]
    exact Measure.prod_mono le_rfl (hmap i)

end Mettapedia.ProbabilityTheory.FlipInformation
