import Mettapedia.ProbabilityTheory.Moments.GaussianDivergence
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Wick ordering as inverse Gaussian translation

On a finite product of standard real Gaussians every polynomial in
the translation vector is the expectation of a unique polynomial of
the translated coordinates. Its degree does not increase. This gives
a polynomial vector correction which cancels a homogeneous term of
the log moment generating function at its first occurrence.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory MvPolynomial Finset

namespace ProbabilityTheory.GaussianMoments.Polynomial

variable {ι : Type*}

def shift (h : ι → ℝ) : Poly ι →ₐ[ℝ] Poly ι :=
  aeval (fun i => X i + C (h i))

theorem eval_shift (h x : ι → ℝ) (p : Poly ι) :
    eval x (shift h p) = eval (x+h) p := by
  induction p using MvPolynomial.induction_on with
  | C => simp [shift]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul]
    simp [shift]

theorem partial_shift (i : ι) (h : ι → ℝ) (p : Poly ι) :
    pderiv i (shift h p) = shift h (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C => simp [shift]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul,pderiv_mul,pderiv_mul,hp,map_add,map_mul,map_mul]
    by_cases hji : j = i
    · subst j
      simp [shift]
    · simp [shift, pderiv_X_of_ne hji]

variable [Fintype ι]

theorem mean_shift_raise (h : ι → ℝ) (i : ι) (p : Poly ι) :
    mean (shift h (raise i p)) = h i * mean (shift h p) := by
  have he : shift h (raise i p) = raise i (shift h p) + (h i) • shift h p := by
    rw [raise, map_sub, map_mul, ← partial_shift, raise, smul_eq_C_mul]
    simp only [shift, aeval_X]
    ring
  rw [he,map_add,mean_raise,zero_add,map_smul,smul_eq_mul]
lemma partial_degree_le (p : Poly ι) (i : ι) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun d hd => ?_
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hd))
  rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype d _ (by simp)]
  exact sum_le_sum fun j _ => by simp

lemma raise_degree_le (p : Poly ι) (i : ι) :
    (raise i p).totalDegree ≤ p.totalDegree + 1 := by
  unfold raise
  refine (totalDegree_sub _ _).trans (max_le ?_ ((partial_degree_le p i).trans (by omega)))
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X, add_comm]

private lemma exists_on_monomial (d : ι →₀ ℕ) (a : ℝ) :
    ∃ q : Poly ι, q.totalDegree ≤ (monomial d a).totalDegree ∧
      ∀ h, mean (shift h q) = eval h (monomial d a) := by
  refine induction_on_monomial (motive := fun p : Poly ι =>
     ∃ q : Poly ι, q.totalDegree ≤ p.totalDegree ∧ ∀ h, mean (shift h q) = eval h p)
       ?_ ?_ d a
  · intro c
    refine ⟨C c, le_rfl, fun h => ?_⟩
    change (∫ x, eval x (shift h (C c)) ∂white ι) = _
    simp [shift]
  · intro p i hp
    by_cases hn : p = 0
    · exact ⟨0, by simp [hn]⟩
    obtain ⟨q,hq,he⟩ := hp
    refine ⟨raise i q, ?_, ?_⟩
    · rw [totalDegree_mul_of_isDomain hn (X_ne_zero i), totalDegree_X]
      exact (raise_degree_le q i).trans (Nat.add_le_add_right hq _)
    · intro h
      rw [mean_shift_raise, he, map_mul, eval_X, mul_comm]

private def wickMonomial (d : ι →₀ ℕ) : Poly ι :=
  (exists_on_monomial d 1).choose

/-- Wick ordering, extended linearly from monomials. -/
def wick : Poly ι →ₗ[ℝ] Poly ι :=
  (basisMonomials ι ℝ).constr ℝ wickMonomial

lemma wick_monomial (d : ι →₀ ℕ) (a : ℝ) :
    wick (monomial d a) = a • wickMonomial d := by
  have he : monomial d a = a • basisMonomials ι ℝ d := by
    rw [coe_basisMonomials, ← map_smul, smul_eq_mul, mul_one]
  rw [he,map_smul,wick,Module.Basis.constr_basis]

theorem wick_mean (h : ι → ℝ) (p : Poly ι) :
    mean (shift h (wick p)) = eval h p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial d a =>
    rw [wick_monomial,map_smul,map_smul,smul_eq_mul,wickMonomial,
      (exists_on_monomial d 1).choose_spec.2 h]
    simp [eval_monomial]

theorem wick_degree (p : Poly ι) : (wick p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun d hd => ?_
  rw [wick_monomial]
  exact (totalDegree_smul_le _ _).trans (((exists_on_monomial d 1).choose_spec.1).trans
    ((totalDegree_monomial_le _ _).trans (le_totalDegree hd)))

theorem wick_injective : Function.Injective (wick (ι := ι)) := by
  intro p q hpq
  apply MvPolynomial.funext
  intro h
  rw [← wick_mean h p, hpq, wick_mean]

theorem wick_surjective : Function.Surjective (wick (ι := ι)) := by
  intro q
  let S := restrictTotalDegree ι ℝ q.totalDegree
  have hw (p : Poly ι) (hp : p ∈ S) : wick p ∈ S :=
    (mem_restrictTotalDegree _ _ _).mpr
      ((wick_degree p).trans ((mem_restrictTotalDegree _ _ _).mp hp))
  have hi : Function.Injective (wick.restrict hw) := by
    intro x y he
    exact Subtype.ext (wick_injective (congrArg Subtype.val he))
  obtain ⟨p,hp⟩ := LinearMap.injective_iff_surjective.mp hi
    ⟨q,(mem_restrictTotalDegree _ _ _).mpr le_rfl⟩
  exact ⟨p,congrArg Subtype.val hp⟩

/-- Translated expectations determine the polynomial uniquely. -/
theorem eq_wick_iff (p q : Poly ι) :
    q = wick p ↔ ∀ h : ι → ℝ, (∫ x, eval (x+h) q ∂white ι) = eval h p := by
  have hv (r : Poly ι) (h : ι → ℝ) :
      (∫ x, eval (x+h) (wick r) ∂white ι) = eval h r := by
    simp_rw [← eval_shift]
    exact wick_mean h r
  obtain ⟨r,rfl⟩ := wick_surjective q
  simp_rw [hv, wick_injective.eq_iff]
  exact ⟨fun h => h ▸ fun _ => rfl, MvPolynomial.funext⟩

theorem wick_mul_X (i : ι) (p : Poly ι) :
    wick (p * X i) = raise i (wick p) := by
  symm
  apply (eq_wick_iff _ _).mpr
  intro h
  simp_rw [← eval_shift]
  change mean (shift h _) = _
  rw [mean_shift_raise,wick_mean,map_mul,eval_X,mul_comm]

/-- At first occurrence, divide the gradient of a positive-degree
homogeneous error by its degree and Wick order each component. -/
def correction (n : ℕ) (p : Poly ι) (i : ι) :=
  (-(n:ℝ)⁻¹) • wick (pderiv i p)

theorem correction_degree {p : Poly ι} {n : ℕ} (hp : p.IsHomogeneous n) (i : ι) :
    (correction n p i).totalDegree ≤ n-1 :=
  (totalDegree_smul_le _ _).trans ((wick_degree _).trans
    (hp.pderiv (i := i)).totalDegree_le)

theorem correction_mean {p : Poly ι} {n : ℕ} (hn : 0 < n) (hp : p.IsHomogeneous n)
    (h : ι → ℝ) :
    (∑ i, h i * mean (shift h (correction n p i))) = -eval h p := by
  have he := congrArg (eval h) hp.sum_X_mul_pderiv
  simp only [map_sum,map_mul,eval_X,map_natCast,nsmul_eq_mul] at he
  simp only [correction,map_smul,smul_eq_mul,wick_mean]
  simp_rw [mul_left_comm _ (-(n:ℝ)⁻¹),← mul_sum,he]
  have hc : (n:ℝ) ≠ 0 := by positivity
  field_simp

/-- Sum over the degrees present in the error, omitting a vacuum term. -/
def cancel (p : Poly ι) (i : ι) :=
  ∑ n ∈ range (p.totalDegree+1), correction n (homogeneousComponent n p) i

theorem cancel_degree (p : Poly ι) (i : ι) :
    (cancel p i).totalDegree ≤ p.totalDegree-1 := by
  refine totalDegree_finsetSum_le fun n hn =>
    (correction_degree (homogeneousComponent_isHomogeneous n p) i).trans ?_
  exact Nat.sub_le_sub_right (Nat.le_of_lt_succ (mem_range.mp hn)) 1

theorem cancel_mean {p : Poly ι} (hp : eval (0 : ι → ℝ) p = 0) (h : ι → ℝ) :
    (∑ i, h i * mean (shift h (cancel p i))) = -eval h p := by
  have hc : coeff 0 p = 0 := by simpa only [eval_zero,constantCoeff_eq] using hp
  simp only [cancel,map_sum,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [← sum_homogeneousComponent p, map_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : n = 0
  · simp [hn,hc,correction]
  exact correction_mean (Nat.pos_of_ne_zero hn) (homogeneousComponent_isHomogeneous n p) h

/-- This is an integral identity on the standard product Gaussian.
It uses only a polynomial insertion, even when the exponential of
that insertion would fail to be integrable. -/
theorem cancel_integral {p : Poly ι} (hp : eval (0 : ι → ℝ) p = 0) (h : ι → ℝ) :
    (∫ x, ∑ i, h i * eval (x+h) (cancel p i) ∂white ι) = -eval h p := by
  simp_rw [← eval_shift]
  rw [integral_finsetSum _ (fun i _ => (integrable (shift h (cancel p i))).const_mul (h i))]
  simp_rw [integral_const_mul]
  exact cancel_mean hp h

/-- Equivalently, the Gaussian divergence cancels the Wick ordered
error as a polynomial identity, including all lower degrees. -/
theorem cancel_divergence {p : Poly ι} (hp : eval (0 : ι → ℝ) p = 0) :
    divergence (cancel p) = -wick p := by
  rw [← map_neg]
  apply (eq_wick_iff _ _).mpr
  intro h
  simp_rw [← eval_shift]
  change mean (shift h _) = _
  simp only [divergence,map_sum,mean_shift_raise,map_neg]
  exact cancel_mean hp h

lemma wick_C (c : ℝ) : wick (C c : Poly ι) = C c := by
  symm
  apply (eq_wick_iff _ _).mpr
  simp

lemma partial_wick (i : ι) (p : Poly ι) : pderiv i (wick p) = wick (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [wick_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [wick_mul_X,partial_raise,hp,pderiv_mul,map_add,wick_mul_X]
    by_cases h : j = i
    · simp [h]
    · simp [h,pderiv_X_of_ne h]

def potential (p : Poly ι) :=
  ∑ n ∈ range (p.totalDegree+1), (-(n:ℝ)⁻¹) • wick (homogeneousComponent n p)

theorem partial_potential (p : Poly ι) (i : ι) :
    pderiv i (potential p) = cancel p i := by
  simp only [potential,cancel,map_sum,(pderiv i).map_smul,partial_wick,correction]

/-- Every solution of the Gaussian divergence equation differs from the
gradient solution by an orthogonal vector field. -/
theorem cancel_pythagoras {p : Poly ι} (hp : eval (0 : ι → ℝ) p = 0)
    (f : ι → Poly ι) (hf : divergence f = -wick p) :
    (∑ i, mean ((f i)^2)) = (∑ i, mean ((cancel p i)^2)) +
      ∑ i, mean ((f i - cancel p i)^2) := by
  have he := congrArg (fun r => mean (r * potential p)) (hf.trans (cancel_divergence hp).symm)
  simp only [divergence_adjoint,partial_potential] at he
  have he' (i : ι) :
      mean ((f i - cancel p i)^2) =
      mean ((f i)^2) + mean (cancel p i * cancel p i)
        - (mean (f i * cancel p i) + mean (f i * cancel p i)) := by
    rw [show (f i - cancel p i)^2 = (f i)^2 + cancel p i * cancel p i -
        (f i * cancel p i + f i * cancel p i) by ring,map_sub,map_add,map_add]
  simp only [he',sum_sub_distrib,sum_add_distrib,he]
  simp only [pow_two]
  ring

theorem cancel_minimal {p : Poly ι} (hp : eval (0 : ι → ℝ) p = 0)
    (f : ι → Poly ι) (hf : divergence f = -wick p) :
    (∑ i, mean ((cancel p i)^2)) ≤ ∑ i, mean ((f i)^2) := by
  rw [cancel_pythagoras hp f hf]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => square_nonneg _)

/-- The energy of the correction, including the squared norm of its
Jacobian, equals the squared norm of the Wick ordered error. -/
theorem cancel_energy {p : Poly ι} (hp : eval (0 : ι → ℝ) p = 0) :
    (∑ i, mean ((cancel p i)^2)) + (∑ i, ∑ j, mean ((pderiv i (cancel p j))^2)) =
      mean ((wick p)^2) := by
  have hs (i j : ι) : pderiv j (cancel p i) = pderiv i (cancel p j) := by
    rw [← partial_potential, ← partial_potential, partial_comm]
  have he := divergence_square (cancel p)
  rw [cancel_divergence hp, neg_sq] at he
  rw [he]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  rw [hs i j,pow_two]

end ProbabilityTheory.GaussianMoments.Polynomial
