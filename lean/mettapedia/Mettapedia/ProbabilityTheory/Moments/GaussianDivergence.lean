import Mettapedia.ProbabilityTheory.Moments.GaussianTriangle
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Gaussian divergence on polynomials

For a finite product of standard real Gaussians, the adjoint of the partial
derivative is multiplication by a coordinate minus the partial derivative.
This gives a dimension-free second moment estimate for the divergence.
Splitting coordinates into discarded and retained sets, every polynomial
correction of the retained variable decomposes into its exact conditional
mean and the retained component of a field of zero Gaussian divergence.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory MvPolynomial Finset

namespace ProbabilityTheory.GaussianMoments

namespace Polynomial

variable {ι : Type*}

abbrev Poly (ι : Type*) := MvPolynomial ι ℝ

/-- Gaussian creation operator in one coordinate. -/
def raise (i : ι) (p : Poly ι) := X i * p - pderiv i p

lemma raise_add (i : ι) (p q : Poly ι) : raise i (p + q) = raise i p + raise i q := by
  simp only [raise, map_add, mul_add]
  ring

@[simp] lemma raise_zero (i : ι) : raise i 0 = 0 := by simp [raise]

lemma raise_sum {α : Type*} (i : ι) (s : Finset α) (f : α → Poly ι) :
    raise i (∑ j ∈ s, f j) = ∑ j ∈ s, raise i (f j) := by
  simp only [raise, map_sum, Finset.mul_sum, Finset.sum_sub_distrib]

lemma partial_comm (i j : ι) (p : Poly ι) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [pderiv_mul, map_add, hp]
    have H (a b : ι) : pderiv a (pderiv b (X k : Poly ι)) = 0 := by
      by_cases h : k = b
      · subst b
        rw [pderiv_X_self, pderiv_one]
      · rw [pderiv_X_of_ne h, map_zero]
    rw [H, H]
    ring

lemma raise_comm (i j : ι) (p : Poly ι) :
    raise i (raise j p) = raise j (raise i p) := by
  classical
  simp only [raise, map_sub, pderiv_mul, partial_comm i j]
  by_cases h : i = j
  · subst j
    rfl
  · rw [pderiv_X_of_ne h, pderiv_X_of_ne (Ne.symm h)]
    ring

variable [Fintype ι]

/-- The probability used on all polynomial coordinates. -/
abbrev white (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => gaussianReal 0 1)

private lemma power_integrable (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 1) := by
  by_cases h : n = 0
  · simp [h]
  · have hi := (IsGaussian.memLp_id (gaussianReal 0 1) n (by simp)).integrable_norm_pow h
    apply hi.mono' (by fun_prop)
    exact .of_forall fun x => by simp

private lemma eval_mono (d : ι →₀ ℕ) (a : ℝ) (x : ι → ℝ) :
    eval x (monomial d a) = a * ∏ i, x i ^ d i := by
  rw [eval_monomial, Finsupp.prod_fintype d _ (fun i => pow_zero (x i))]

lemma integrable (p : Poly ι) :
    Integrable (fun x => eval x p) (white ι) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    simp_rw [eval_mono]
    exact (Integrable.fintype_prod (fun i => power_integrable (d i))).const_mul a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq

/-- Expectation is a genuine integral on all polynomials. -/
def mean : Poly ι →ₗ[ℝ] ℝ where
  toFun p := ∫ x, eval x p ∂white ι
  map_add' p q := by simp only [map_add, integral_add (integrable p) (integrable q)]
  map_smul' c p := by
    simp only [smul_eq_C_mul, map_mul, eval_C, integral_const_mul, RingHom.id_apply, smul_eq_mul]

private def moment (n : ℕ) := ∫ x : ℝ, x^n ∂gaussianReal 0 1

private lemma moment_succ (n : ℕ) : moment (n+1) = n * moment (n-1) := by
  cases n with
  | zero => simp [moment, integral_id_gaussianReal]
  | succ n => simp [moment, moment_step]

lemma mean_monomial (d : ι →₀ ℕ) (a : ℝ) :
    mean (monomial d a) = a * ∏ i, (∫ x : ℝ, x^(d i) ∂gaussianReal 0 1) := by
  change (∫ x, eval x (monomial d a) ∂white ι) = _
  simp_rw [eval_mono, integral_const_mul]
  rw [integral_fintype_prod_eq_prod (fun i x => x^(d i))]

lemma mean_raise (i : ι) (p : Poly ι) : mean (raise i p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [raise_add, map_add, hp, hq, zero_add]
  | monomial d a =>
    rw [raise, map_sub, X, monomial_mul_monomial, pderiv_monomial, one_mul, sub_eq_zero,
      mean_monomial, mean_monomial]
    change a * (∏ j, moment ((Finsupp.single i 1 + d : ι →₀ ℕ) j)) =
      (a * ↑(d i)) * ∏ j, moment ((d - Finsupp.single i 1 : ι →₀ ℕ) j)
    rw [← mul_prod_erase _ _ (mem_univ i),
      ← mul_prod_erase _ (fun j => moment ((d - Finsupp.single i 1 : ι →₀ ℕ) j)) (mem_univ i)]
    have he : (∏ j ∈ univ.erase i, moment ((Finsupp.single i 1 + d : ι →₀ ℕ) j)) =
        ∏ j ∈ univ.erase i, moment ((d - Finsupp.single i 1 : ι →₀ ℕ) j) := by
      exact prod_congr rfl fun j hj => by simp [Finsupp.single_eq_of_ne (mem_erase.mp hj).1]
    rw [he, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same, add_comm 1,
      moment_succ]
    ring

lemma adjoint (i : ι) (p q : Poly ι) : mean (raise i p * q) = mean (p * pderiv i q) := by
  have he : raise i p * q = raise i (p*q) + p * pderiv i q := by
    simp only [raise, pderiv_mul]
    ring
  rw [he, map_add, mean_raise, zero_add]

/-- Divergence relative to a product of standard Gaussian densities, with
the sign chosen to make it the adjoint of the gradient. -/
def divergence (f : ι → Poly ι) : Poly ι := ∑ i, raise i (f i)

omit [Fintype ι] in
lemma partial_raise [DecidableEq ι] (i j : ι) (p : Poly ι) :
    pderiv i (raise j p) = raise j (pderiv i p) + (if j = i then p else 0) := by
  simp only [raise, map_sub, pderiv_mul, partial_comm i j]
  by_cases h : j = i
  · subst j
    rw [pderiv_X_self, ite_eq_left rfl]
    ring
  · rw [pderiv_X_of_ne h, ite_eq_right h]
    ring

lemma deriv_divergence (i : ι) (f : ι → Poly ι) :
    pderiv i (divergence f) = f i + divergence (fun j => pderiv i (f j)) := by
  classical
  simp only [divergence, map_sum, partial_raise, sum_add_distrib]
  simp [add_comm]

lemma divergence_adjoint (f : ι → Poly ι) (p : Poly ι) :
    mean (divergence f * p) = ∑ i, mean (f i * pderiv i p) := by
  simp only [divergence, sum_mul, map_sum, adjoint]

/-- The second term is the trace of the square of the Jacobian. -/
theorem divergence_square (f : ι → Poly ι) :
    mean ((divergence f)^2) =
      (∑ i, mean ((f i)^2)) + ∑ i, ∑ j, mean (pderiv i (f j) * pderiv j (f i)) := by
  rw [pow_two, divergence_adjoint, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [deriv_divergence, mul_add, map_add, pow_two, mul_comm _ (divergence _), divergence_adjoint]

lemma square_nonneg (p : Poly ι) : 0 ≤ mean (p^2) := by
  change 0 ≤ ∫ x, eval x (p^2) ∂white ι
  exact integral_nonneg fun x => by rw [map_pow]; exact sq_nonneg _

/-- The bound uses the Hilbert--Schmidt norm without a dimension multiplier. -/
theorem divergence_square_le (f : ι → Poly ι) :
    mean ((divergence f)^2) ≤
      (∑ i, mean ((f i)^2)) + ∑ i, ∑ j, mean ((pderiv i (f j))^2) := by
  rw [divergence_square]
  apply add_le_add le_rfl
  have he (a b : Poly ι) :
      mean (a*b) ≤ (mean (a^2) + mean (b^2))/2 := by
    have hg := square_nonneg (a-b)
    rw [show (a-b)^2 = a^2 + b^2 - (a*b + a*b) by ring, map_sub, map_add, map_add] at hg
    linarith
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    he (pderiv i (f j)) (pderiv j (f i))).trans ?_
  simp only [← sum_div, sum_add_distrib]
  rw [sum_comm (f := fun i j => mean ((pderiv j (f i))^2))]
  exact le_of_eq (by ring)

private inductive Hermite : Poly ι → Prop
  | const (a : ℝ) : Hermite (C a)
  | add {p q : Poly ι} : Hermite p → Hermite q → Hermite (p + q)
  | create (i : ι) {p : Poly ι} : Hermite p → Hermite (raise i p)

omit [Fintype ι] in
private lemma Hermite.partial {p : Poly ι} (hp : Hermite p) (i : ι) :
    Hermite (pderiv i p) := by
  classical
  have hz : Hermite (0 : Poly ι) := by simpa using (Hermite.const (ι := ι) 0)
  induction hp with
  | const a => rw [pderiv_C]; exact hz
  | add _ _ hp hq => rw [map_add]; exact .add hp hq
  | create j h ih =>
    rw [partial_raise]
    refine .add (.create j ih) ?_
    split
    · exact h
    · exact hz

omit [Fintype ι] in
private lemma hermite (p : Poly ι) : Hermite p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact .const a
  | add _ _ hp hq => exact .add hp hq
  | mul_X p i hp =>
    rw [show p * X i = raise i p + pderiv i p by rw [raise, sub_add_cancel, mul_comm]]
    exact .add (.create i hp) (hp.partial i)

variable {κ : Type*}

private lemma split (p : Poly (ι ⊕ κ)) :
    ∃ (q : Poly κ) (b : ι → Poly (ι ⊕ κ)),
      p = rename Sum.inr q + ∑ j, raise (.inl j) (b j) := by
  classical
  induction hermite p with
  | const a => exact ⟨C a, 0, by simp⟩
  | add _ _ hp hq =>
    obtain ⟨a,b,rfl⟩ := hp
    obtain ⟨c,d,rfl⟩ := hq
    refine ⟨a+c,b+d,?_⟩
    simp only [map_add, Pi.add_apply, raise_add, sum_add_distrib]
    abel
  | @create i p _ ih =>
    cases i with
    | inl i =>
      refine ⟨0,fun j => if j = i then p else 0,?_⟩
      rw [map_zero, zero_add, sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    | inr i =>
      obtain ⟨a,b,rfl⟩ := ih
      refine ⟨raise i a, fun j => raise (.inr i) (b j), ?_⟩
      rw [raise_add, raise_sum]
      have h : raise (Sum.inr (α := ι) i) (rename .inr a) =
          rename .inr (raise i a) := by
        simp only [raise, pderiv_rename Sum.inr_injective, map_sub, map_mul, rename_X]
      rw [h]
      exact congrArg (_ + ·) (sum_congr rfl fun j _ => raise_comm _ _ _)

private def specialize (y : κ → ℝ) :
    Poly (ι ⊕ κ) →ₐ[ℝ] Poly ι := aeval (Sum.elim X (C ∘ y))

omit [Fintype ι] in
private lemma at_fixed (y : κ → ℝ) (z : ι → ℝ) (p : Poly (ι ⊕ κ)) :
    eval z (specialize y p) = eval (Sum.elim z y) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [specialize]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    cases i <;> simp [specialize]

omit [Fintype ι] in
private lemma specialize_keep (y : κ → ℝ) (q : Poly κ) :
    specialize (ι := ι) y (rename .inr q) = C (eval y q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [specialize]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    simp [specialize]

omit [Fintype ι] in
private lemma specialize_raise (y : κ → ℝ) (j : ι) (p : Poly (ι ⊕ κ)) :
    specialize y (raise (.inl j) p) = raise j (specialize y p) := by
  simp [specialize, raise, aeval_sumElim_pderiv_inl]

/-- At every retained point the discarded divergence integrates to zero. -/
theorem integrate_split (q : Poly κ) (b : ι → Poly (ι ⊕ κ)) (y : κ → ℝ) :
    (∫ z, eval (Sum.elim z y) (rename .inr q + ∑ j, raise (.inl j) (b j)) ∂white ι) =
      eval y q := by
  simp_rw [← at_fixed]
  change mean (specialize y _) = _
  rw [map_add, specialize_keep, map_sum, map_add, map_sum]
  simp only [specialize_raise, mean_raise, sum_const_zero, add_zero]
  change (∫ z, eval z (C (eval y q)) ∂white ι) = _
  simp

/-- For any polynomial response, keep its exact conditional Gaussian mean.
The remaining input in the retained coordinates admits a polynomial
completion on the discarded coordinates with zero joint Gaussian divergence. -/
theorem complete [Fintype κ] (A : κ → Poly (ι ⊕ κ)) :
    ∃ (q : κ → Poly κ) (c : ι → Poly (ι ⊕ κ)),
      (∀ i y, eval y (q i) = ∫ z, eval (Sum.elim z y) (A i) ∂white ι) ∧
      (∑ i, raise (.inr i) (A i - rename .inr (q i))) +
        (∑ j, raise (.inl j) (c j)) = 0 := by
  choose q b hb using fun i => split (A i)
  refine ⟨q, fun j => -(∑ i, raise (.inr i) (b i j)), ?_, ?_⟩
  · intro i y
    rw [hb, integrate_split]
  · have hn (i : ι ⊕ κ) (p : Poly (ι ⊕ κ)) : raise i (-p) = -raise i p := by
      rw [raise, raise, map_neg]
      ring
    simp only [hb, add_sub_cancel_left, hn, raise_sum, sum_neg_distrib]
    rw [sum_comm, ← sub_eq_add_neg, sub_eq_zero]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => raise_comm _ _ _

end Polynomial
end ProbabilityTheory.GaussianMoments
