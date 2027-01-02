import Mathlib.Data.Real.Sign
import Mettapedia.QuantumTheory.YangMills.TransferTrace

/-!
# Residence in a transition region

A single observation on a periodic cylinder bounds the probability of
many successive observations on an open cylinder. This applies to
nonsymmetric slab kernels. When the observable can change sign only by
a rapid excursion or a long stay in the middle, it bounds the loss in
the transfer sector detected by that sign.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.CompactTransferGap.IntegralKernel

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
    [BorelSpace X] [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- At one endpoint the observation is omitted in the upper bound.
Both sides use the same normalized slab operator. -/
theorem residence_norm {A P : C(X × X, ℝ)} (ha : ∀ p, 0 ≤ A p) (hp : ∀ p, A p ≤ P p)
    (v : Hilbert μ) :
    ‖operator μ A v‖ ^ 2 ≤ (∫ p, A p * P p ∂μ.prod μ) * ‖v‖ ^ 2 := by
  let S := sectionMap μ A
  have hf : Integrable (fun x => ‖S x‖ ^ 2) μ := integrable_continuous_fun _ (by fun_prop)
  have he : (∫ x, ‖S x‖ ^ 2 ∂μ) = ∫ p, (A p)^2 ∂μ.prod μ := by
    rw [integral_prod _ (integrable_continuous_fun _ (by fun_prop))]
    apply integral_congr_ae
    filter_upwards with x
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (A.curry x)] with y hy
    change S x y * S x y = A (x,y) ^ 2
    exact (congrArg (fun z : ℝ => z*z) hy).trans (sq _).symm
  have hb : (∫ x, ‖S x‖ ^ 2 ∂μ) ≤ ∫ p, A p * P p ∂μ.prod μ := by
    rw [he]
    exact integral_mono (integrable_continuous_fun _ (by fun_prop))
      (integrable_continuous_fun _ (by fun_prop)) fun p => by
        simpa [sq] using mul_le_mul_of_nonneg_left (hp p) (ha p)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (sq_nonneg ‖v‖))
  rw [← integral_mul_const, ← real_inner_self_eq_norm_sq (operator μ A v), L2.inner_def]
  apply integral_mono_of_nonneg
  · filter_upwards with x
    exact mul_self_nonneg ((operator μ A v) x)
  · exact hf.mul_const _
  filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 μ ℝ (toContinuous μ A v)] with x hx
  change (operator μ A v) x * (operator μ A v) x ≤ ‖S x‖ ^ 2 * ‖v‖ ^ 2
  change (operator μ A v) x = ⟪S x, v⟫ at hx
  rw [hx]
  rw [← sq, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _

theorem residence {A P : C(X × X, ℝ)} (ha : ∀ p, 0 ≤ A p) (hp : ∀ p, A p ≤ P p)
    {r : ℝ} (hr : 0 ≤ r) (hc : (∫ p, A p * P p ∂μ.prod μ) ≤ r^2)
    {v : Hilbert μ} (hv : ‖v‖ ≤ 1) (n : ℕ) :
    |⟪v, (operator μ A ^ n) v⟫| ≤ r ^ n := by
  have hw (m : ℕ) : ‖(operator μ A ^ m) v‖ ≤ r ^ m := by
    induction m with
    | zero => simpa
    | succ m ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp]
      set w := (operator μ A ^ m) v
      refine le_trans (b := r * ‖w‖) ?_ (mul_le_mul_of_nonneg_left ih hr)
      have h := (residence_norm ha hp w).trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
      rw [← mul_pow] at h
      exact le_of_sq_le_sq h (by positivity)
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hv).trans (hw n))

namespace SignRecord

open Real Finset

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν]

/-- Every sample lies in the transition region between the two signs. -/
def middle {n : ℕ} (f : Fin n → Ω → ℝ) : Set Ω := {ω | ∀ j, |f j ω| ≤ 3/4}

theorem measurable_middle {n : ℕ} {f : Fin n → Ω → ℝ} (hf : ∀ j, Measurable (f j)) :
    MeasurableSet (middle f) := by
  simp only [middle, Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_le (continuous_abs.measurable.comp (hf j)) measurable_const

/-- The selected product of signs is a character observable for independent flips. -/
def read (x : ι → Ω → ℝ) (ω : Ω) : ℝ := ∏ i, sign (x i ω)

omit [MeasurableSpace Ω] in
lemma abs_read (x : ι → Ω → ℝ) (ω : Ω) : |read x ω| ≤ 1 := by
  rw [read, Finset.abs_prod]
  apply prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro i _
  rcases sign_apply_eq (x i ω) with h|h|h <;> simp [h]

private lemma measurable_read {x : ι → Ω → ℝ} (hx : ∀ i, Measurable (x i)) :
    Measurable (read x) := by
  unfold read
  apply Finset.measurable_prod
  intro i _
  exact Measurable.ite (measurableSet_lt (hx i) measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const (hx i)) measurable_const measurable_const)

private lemma same {x y d : ℝ} (hd : d < 1/4) (hx : 1/2 < |x|) (h : |x-y| ≤ d) :
    sign x * sign y = 1 := by
  rcases abs_lt.mp (h.trans_lt hd) with ⟨hl,hu⟩
  rcases lt_abs.mp hx with g|g
  · rw [sign_of_pos (by linarith : 0 < x), sign_of_pos (by linarith : 0 < y), one_mul]
  · rw [sign_of_neg (by linarith : x < 0), sign_of_neg (by linarith : y < 0)]
    norm_num

variable {n : ℕ} {s : ℝ} {x y D : ι → Ω → ℝ} {f : ι → Fin n → Ω → ℝ}

/-- The bound is additive over the selected signs and requires no independence. -/
theorem loss (hx : ∀ i, Measurable (x i)) (hy : ∀ i, Measurable (y i))
    (hf : ∀ i j, Measurable (f i j)) (hs : 0 ≤ s)
    (hi : ∀ i, Integrable (fun ω => exp (s * D i ω)) ν)
    (hd : ∀ i ω, |x i ω - y i ω| ≤ D i ω)
    (hpath : ∀ i j ω, |x i ω - f i j ω| ≤ D i ω) :
    1 - (∫ ω, read x ω * read y ω ∂ν) ≤
      2 * ∑ i, (exp (-s/4) * (∫ ω, exp (s * D i ω) ∂ν) + ν.real (middle (f i))) := by
  let c (i : ι) (ω : Ω) :=
    exp (-s/4) * exp (s * D i ω) + (middle (f i)).indicator (fun _ => (1:ℝ)) ω
  have hc (i : ι) : Integrable (c i) ν :=
    ((hi i).const_mul _).add ((integrable_const _).indicator (measurable_middle (hf i)))
  have hb (i : ι) (ω : Ω) : 0 ≤ c i ω :=
    add_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have he (ω : Ω) : |read x ω * read y ω| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_one₀ (abs_read x ω) (abs_nonneg _) (abs_read y ω))
  have hr : Integrable (fun ω => read x ω * read y ω) ν :=
    Integrable.mono' (integrable_const (1 : ℝ))
      ((measurable_read hx).mul (measurable_read hy)).aestronglyMeasurable
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (he ω))
  have hp (ω : Ω) :
      1 - read x ω * read y ω ≤ 2 * ∑ i, c i ω := by
    by_cases h : ∀ i, sign (x i ω) * sign (y i ω) = 1
    · simp only [read, ← Finset.prod_mul_distrib, h, prod_const_one, sub_self]
      exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => hb i ω)
    push Not at h
    obtain ⟨i,hi'⟩ := h
    have hu : 1 ≤ c i ω := by
      by_cases hw : 1/4 ≤ D i ω
      · refine le_add_of_le_of_nonneg ?_ (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
        rw [← Real.exp_add, Real.one_le_exp_iff]
        nlinarith
      have ha : ω ∈ middle (f i) := by
        have hg : |x i ω| ≤ 1/2 := le_of_not_gt fun h' => hi' (same (lt_of_not_ge hw) h' (hd i ω))
        intro j
        have hj := abs_le.mp (hpath i j ω)
        rw [abs_le] at hg ⊢
        constructor <;> linarith
      unfold c
      rw [Set.indicator_of_mem ha]
      exact le_add_of_nonneg_left (by positivity)
    have hw := hu.trans (single_le_sum (f := fun i => c i ω) (fun j _ => hb j ω) (mem_univ i))
    linarith [(abs_le.mp (he ω)).1]
  have h := integral_mono ((integrable_const 1).sub hr)
    ((integrable_finsetSum _ (fun i _ => hc i)).const_mul 2) hp
  simp only [Pi.sub_apply] at h
  rw [integral_sub (integrable_const _) hr, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_finsetSum _ (fun i _ => hc i)] at h
  refine h.trans_eq (congrArg (2 * ·) (sum_congr rfl fun i _ => ?_))
  unfold c
  rw [integral_add ((hi i).const_mul _) ((integrable_const _).indicator (measurable_middle (hf i))),
    integral_const_mul, integral_indicator (measurable_middle (hf i)), setIntegral_const, smul_eq_mul, mul_one]

/-- The gap times the length of the free interval is bounded from above.
The open law identifies the residence events with powers of observed
slabs. The second identification transports the two character readings to
unit-ball vectors at opposite ends of that interval in the chosen sector. -/
theorem gap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : ι → C(X × X, ℝ)} {P : C(X × X, ℝ)}
    {v : Hilbert μ} {r : ι → ℝ} {a b d : ℝ} {T : H →L[ℝ] H} {u w : H}
    (hx : ∀ i, Measurable (x i)) (hy : ∀ i, Measurable (y i))
    (hf : ∀ i j, Measurable (f i j)) (hs : 0 ≤ s)
    (hi : ∀ i, Integrable (fun ω => exp (s * D i ω)) ν)
    (hd : ∀ i ω, |x i ω - y i ω| ≤ D i ω)
    (hpath : ∀ i j ω, |x i ω - f i j ω| ≤ D i ω)
    (hA : ∀ i p, 0 ≤ A i p) (hP : ∀ i p, A i p ≤ P p)
    (hr : ∀ i, 0 ≤ r i)
    (hc : ∀ i, (∫ p, A i p * P p ∂μ.prod μ) ≤ r i ^ 2)
    (hv : ‖v‖ ≤ 1) (hm : ∀ i, ν.real (middle (f i)) = ⟪v, (operator μ (A i) ^ n) v⟫)
    (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (he : (∫ ω, read x ω * read y ω ∂ν) = ⟪u, T w⟫)
    (hT : ‖T‖ ≤ exp (-(a*d)))
    (hb : ∑ i, (exp (-s/4) * (∫ ω, exp (s * D i ω) ∂ν) + r i ^ n) ≤ b)
    (hb' : b ≤ 1/4) : a*d ≤ 4*b := by
  have h1 := loss hx hy hf hs hi hd hpath
  rw [he] at h1
  have h2 : (∑ i, (exp (-s/4) * (∫ ω, exp (s * D i ω) ∂ν) + ν.real (middle (f i)))) ≤ b := by
    refine le_trans (sum_le_sum fun i _ => add_le_add le_rfl ?_) hb
    rw [hm]
    exact (le_abs_self _).trans (residence (hA i) (hP i) (hr i) (hc i) hv n)
  have h3 : ⟪u, T w⟫ ≤ exp (-(a*d)) := by
    refine (real_inner_le_norm _ _).trans ?_
    exact ((mul_le_of_le_one_left (norm_nonneg _) hu).trans
      ((T.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hw))).trans hT
  have h4 : 1 - 2*b ≤ exp (-(a*d)) := by linarith
  have hp : 0 < 1 - 2*b := by linarith
  have h5 : (1 - 2*b) * exp (a*d) ≤ 1 := by
    rw [← le_div_iff₀ (Real.exp_pos _), one_div, ← exp_neg]
    exact h4
  have h6 := (mul_le_mul_of_nonneg_left (add_one_le_exp (a*d)) hp.le).trans h5
  have hb0 : 0 ≤ b := le_trans (sum_nonneg fun i _ =>
      add_nonneg (mul_nonneg (exp_pos _).le (integral_nonneg (fun _ => (exp_pos _).le)))
        (pow_nonneg (hr i) n)) hb
  nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hb')]

end SignRecord
end Mettapedia.QuantumTheory.YangMills.CompactTransferGap.IntegralKernel
