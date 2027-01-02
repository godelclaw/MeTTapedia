import Mettapedia.ProbabilityTheory.Moments.GaussianPathProducts
import Mathlib.Data.Matrix.Mul

/-!
# Moments of ordered matrix products with Gaussian perturbations

An entry of the ordered product is summed over its index paths.
A missing slot in a column contraction costs at most the matrix size.
Using the same Gaussian variables for all copies of the path gives a
moment estimate with a quadratic exponent in the order.
-/

set_option autoImplicit false
noncomputable section

open Finset MvPolynomial MeasureTheory

namespace ProbabilityTheory.GaussianMoments.Polynomial.Ordered

variable {ι E : Type*} {n : ℕ}

private def atTime (x : E) (p : Fin n → E) : Fin (n+1) → E :=
  Fin.cons (α := fun _ => E) x p

private theorem atTime_cons (x y : E) (p : Fin n → E) (i : Fin (n+1)) :
    atTime x (Fin.cons (α := fun _ => E) y p) i.succ = atTime y p i := by
  simp [atTime]

variable [Fintype E] [DecidableEq E]

/-- Column convention. Slot zero acts first. -/
def chain {A : Type*} [Semiring A] (T : Fin n → Matrix E E A) :=
  (List.ofFn T).reverse.prod

private theorem paths {A : Type*} [CommSemiring A]
    (T : Fin n → Matrix E E A) (x y : E) :
    chain T y x = ∑ p : Fin n → E,
      (if y = atTime x p (Fin.last n) then 1 else 0) *
        ∏ j, T j (p j) (atTime x p j.castSucc) := by
  induction n generalizing x with
  | zero => simp [chain,Matrix.one_apply,atTime]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (n := n) (fun _ => E)), Fintype.sum_prod_type]
    unfold chain
    rw [List.ofFn_succ,List.reverse_cons,List.prod_append,List.prod_singleton,Matrix.mul_apply]
    refine sum_congr rfl fun z _ => ?_
    change chain (fun j => T (Fin.succ j)) y z * _ = _
    rw [ih,sum_mul]
    refine sum_congr rfl fun p _ => ?_
    change _ = (if y = atTime x (Fin.cons (α := fun _ => E) z p) (Fin.last n).succ
      then 1 else 0) * ∏ j : Fin (n+1), T j (Fin.cons (α := fun _ => E) z p j)
        (atTime x (Fin.cons (α := fun _ => E) z p) j.castSucc)
    rw [Fin.prod_univ_succ,atTime_cons]
    simp only [Fin.cons_zero,Fin.cons_succ,Fin.castSucc_zero,← Fin.succ_castSucc,atTime_cons]
    rw [show atTime x (Fin.cons (α := fun _ => E) z p) 0 = x by simp [atTime]]
    ring

omit [DecidableEq E] in
private theorem path_bound (B : Fin n → E → E → ℝ)
    (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) (hB : ∀ i x, ∑ y, |B i y x| ≤ v i) (x : E) :
    ∑ p : Fin n → E, ∏ j, |B j (p j) (atTime x p j.castSucc)| ≤ ∏ i, v i := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (n := n) (fun _ => E)),Fintype.sum_prod_type,
      Fin.prod_univ_succ]
    have h := mul_le_mul_of_nonneg_right (hB 0 x) (prod_nonneg
      (s := univ) (fun i : Fin n => fun _ => hv i.succ))
    rw [sum_mul] at h
    refine le_trans (sum_le_sum fun z _ => ?_) h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (fun i => B i.succ) (fun i => v i.succ)
      (fun i => hv i.succ) (fun i => hB i.succ) z) (abs_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun p _ => ?_
    change (∏ j : Fin (n+1), |B j (Fin.cons (α := fun _ => E) z p j)
        (atTime x (Fin.cons (α := fun _ => E) z p) j.castSucc)|) ≤ _
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,Fin.castSucc_zero,← Fin.succ_castSucc,atTime_cons]
    rw [show atTime x (Fin.cons (α := fun _ => E) z p) 0 = x by simp [atTime]]

private def weight {q : ℕ} (x y : E) (p : Fin q → Fin n → E) : ℝ :=
  ∏ c, if y = atTime x (p c) (Fin.last n) then 1 else 0

private def pick {q : ℕ} {A : Type*} (B : Fin n → E → E → A) (x : E)
    (p : Fin q → Fin n → E) (j : Fin q × Fin n) :=
  B j.2 (p j.1 j.2) (atTime x (p j.1) j.2.castSucc)

private theorem omitted {q : ℕ} (t : Finset (Fin q × Fin n)) {B : Fin n → E → E → ℝ}
    (hB : ∀ i x, ∑ y, |B i y x| ≤ 1) (x y : E) :
    ∑ p : Fin q → Fin n → E, |weight x y p| * ∏ j ∈ univ \ t, |pick B x p j| ≤
      1 * (Fintype.card E : ℝ) ^ t.card := by
  let M (c : Fin q) (i : Fin n) (y x : E) : ℝ := if (c,i) ∈ t then 1 else B i y x
  let v (c : Fin q) (i : Fin n) : ℝ := if (c,i) ∈ t then Fintype.card E else 1
  have hv (c i) : 0 ≤ v c i := by unfold v; split <;> positivity
  have hm (c i z) : ∑ w, |M c i w z| ≤ v c i := by
    by_cases h : (c,i) ∈ t
    · simp [M,v,h]
    · simpa [M,v,h] using hB i z
  have hs := prod_le_prod₀
    (s := univ) (fun c _ => sum_nonneg fun p _ => prod_nonneg fun j _ => abs_nonneg _)
    (fun c _ => path_bound (M c) (v c) (hv c) (hm c) x)
  rw [Fintype.prod_sum] at hs
  have he : (∏ c, ∏ i, v c i) = (Fintype.card E : ℝ) ^ t.card := by
    rw [← Fintype.prod_prod_type (fun j : Fin q × Fin n => v j.1 j.2)]
    unfold v
    simp
  rw [he] at hs
  rw [one_mul]
  refine le_trans (sum_le_sum fun p _ => ?_) hs
  have hp : |weight x y p| ≤ 1 := by
    rw [weight,abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => by split <;> simp
  refine le_trans (mul_le_of_le_one_left (prod_nonneg fun _ _ => abs_nonneg _) hp) ?_
  rw [show univ \ t = univ.filter (fun j => j ∉ t) by ext; simp,prod_filter,
    Fintype.prod_prod_type]
  exact le_of_eq (prod_congr rfl fun c _ => prod_congr rfl fun i _ => by
    simp [pick,M,abs_ite])

variable [Fintype ι]

/-- Slot matrices, with a possibly degenerate common Gaussian law. -/
def affine (a : Fin n → E → E → ι → ℝ) (b : Fin n → E → E → ℝ)
    (i : Fin n) : Matrix E E (Poly ι) :=
  Matrix.of fun y x => linear (a i y x) + C (b i y x)

private theorem copies (a : Fin n → E → E → ι → ℝ) (b : Fin n → E → E → ℝ)
    (x y : E) (q : ℕ) :
    (chain (affine a b) y x)^q =
      ∑ p : Fin q → Fin n → E, C (weight x y p) *
        ∏ j, (linear (pick a x p j) + C (pick b x p j)) := by
  have hh (w : Poly ι) : w ^ q = ∏ _c : Fin q, w := by simp
  rw [paths,hh]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [prod_mul_distrib,Fintype.prod_prod_type,weight,map_prod]
  simp [pick,affine]

/-- The order-q moment of an entry of a product of n column
contractions plus a jointly Gaussian perturbation. The covariance
bound is uniform over entries of each pair of factors. -/
theorem moment {a : Fin n → E → E → ι → ℝ} {b : Fin n → E → E → ℝ}
    (hb : ∀ i x, ∑ y, |b i y x| ≤ 1) {w : Fin n → Fin n → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (hc : ∀ i j x y z u, |∑ k, a i y x k * a j u z k| ≤ w i j)
    {v : ℝ} (hv : 0 ≤ v) (hr : ∀ i, ∑ j, w i j ≤ v)
    (x y : E) (q : ℕ) :
    |mean ((chain (affine a b) y x)^q)| ≤
      Real.exp (n * (q:ℝ)^2 * (Fintype.card E : ℝ)^2 * v) := by
  let d := (Fintype.card E : ℝ)
  let W (i j : Fin q × Fin n) := w i.2 j.2
  have hh (i : Fin q × Fin n) :
      ∑ j ∈ univ.erase i, d^2 * W i j ≤ q * d^2 * v := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      (fun j _ _ => mul_nonneg (sq_nonneg _) (hw _ _))) ?_
    rw [← mul_sum,Fintype.sum_prod_type]
    simp only [W,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (hr i.2)
      (show 0 ≤ q * d^2 by positivity)]
  rw [copies]
  refine le_trans (affine_paths (w := W) (a := pick a x)
    (b := pick b x) (u := weight x y) (D := d) (V := q * d^2 * v)
    (fun i j => hw _ _) (fun _ _ _ _ _ _ _ => hc _ _ _ _ _ _)
    (by unfold d; positivity) (by positivity) (fun i _ => hh i)
    zero_le_one (fun t _ => omitted t hb x y)) ?_
  rw [one_mul,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul]
  unfold d
  exact le_of_eq (congrArg Real.exp (by ring))

/-- The even moment estimate with respect to the actual product Gaussian. -/
theorem integral_abs_pow {a : Fin n → E → E → ι → ℝ} {b : Fin n → E → E → ℝ}
    (hb : ∀ i x, ∑ y, |b i y x| ≤ 1) {w : Fin n → Fin n → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (hc : ∀ i j x y z u, |∑ k, a i y x k * a j u z k| ≤ w i j)
    {v : ℝ} (hv : 0 ≤ v) (hr : ∀ i, ∑ j, w i j ≤ v)
    (x y : E) {q : ℕ} (hq : Even q) :
    (∫ z, |eval z (chain (affine a b) y x)| ^ q ∂white ι) ≤
      Real.exp (n * (q:ℝ)^2 * (Fintype.card E : ℝ)^2 * v) := by
  refine le_trans ?_ (moment hb hw hc hv hr x y q)
  refine le_trans ?_ (le_abs_self _)
  change _ ≤ ∫ z, eval z ((chain (affine a b) y x)^q) ∂white ι
  simp only [map_pow,hq.pow_abs,le_refl]

end ProbabilityTheory.GaussianMoments.Polynomial.Ordered
