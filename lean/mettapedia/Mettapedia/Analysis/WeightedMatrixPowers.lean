import Mettapedia.Analysis.LocalizedLogDet

/-!
# Spatial control of powers before summing absolute values

Exponential changes of weight have an even perturbation and a skew
one. For a positive semidefinite step the skew perturbation need
only be charged quadratically. Keeping the original signed powers
allows exponential estimates even when the absolute row sums of
the original matrix exceed one.
-/

set_option autoImplicit false
noncomputable section

open Finset Matrix Real

namespace Mettapedia.Analysis.WeightedMatrixPowers

open LocalizedLogDet

variable {ι : Type*} [Fintype ι] {A E K : Matrix ι ι ℝ} {a s r : ℝ}

/-- The two Schur bounds with one common constant. -/
structure Rows (A : Matrix ι ι ℝ) (s : ℝ) : Prop where
  row : ∀ i, ∑ j, |A i j| ≤ s
  col : ∀ j, ∑ i, |A i j| ≤ s

lemma Rows.bilinear (h : Rows A s) (x y : ι → ℝ) :
    2 * (x ⬝ᵥ A *ᵥ y) ≤ s * (x ⬝ᵥ x + y ⬝ᵥ y) := by
  have he (i j : ι) : 2 * (x i * (A i j * y j)) ≤
      |A i j| * (x i * x i) + |A i j| * (y j * y j) := by
    rcases le_total 0 (A i j) with hh|hh
    · rw [abs_of_nonneg hh]
      nlinarith only [mul_nonneg hh (sq_nonneg (x i - y j))]
    · rw [abs_of_nonpos hh]
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg hh (sq_nonneg (x i + y j))]
  have hh := sum_le_sum (s := univ) fun i _ ↦ sum_le_sum (s := univ) fun j _ ↦ he i j
  simp only [← Finset.mul_sum, sum_add_distrib] at hh
  rw [sum_comm (f := fun i j ↦ |A i j| * (y j * y j))] at hh
  simp only [← Finset.sum_mul] at hh
  rw [mul_add s]
  simp only [dotProduct, mulVec, Finset.mul_sum] at *
  refine hh.trans (add_le_add (sum_le_sum fun i _ ↦ ?_) (sum_le_sum fun j _ ↦ ?_))
  · simpa only [Finset.sum_mul] using mul_le_mul_of_nonneg_right (h.row i) (mul_self_nonneg (x i))
  · simpa only [Finset.sum_mul] using mul_le_mul_of_nonneg_right (h.col j) (mul_self_nonneg (y j))

lemma Rows.scaled (h : Rows K s) (hs : 0 < s) (hr : 0 < r) (x y : ι → ℝ) :
    2 * (x ⬝ᵥ K *ᵥ y) ≤ r * (x ⬝ᵥ x) + s^2/r * (y ⬝ᵥ y) := by
  have hh := h.bilinear (r • x) (s • y)
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hh
  field_simp
  apply le_of_mul_le_mul_left _ hs
  linarith only [hh]

lemma skew_swap (h : Kᵀ = -K) (x y : ι → ℝ) :
    x ⬝ᵥ K *ᵥ y = -(y ⬝ᵥ K *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h, neg_mulVec, neg_dotProduct, dotProduct_comm]

lemma skew_zero (h : Kᵀ = -K) (x : ι → ℝ) : x ⬝ᵥ K *ᵥ x = 0 := by
  linarith only [skew_swap h x x]

def budget (r a s : ℝ) := r + a + s^2/r

/-- Only the even perturbation costs a first-order term. -/
lemma bilinear (ha : Bound A r) (hp : A.PosSemidef) (hr : 0 < r)
    (he : Rows E a) (hk : Rows K s) (hs : 0 < s) (ht : Kᵀ = -K)
    (x y : ι → ℝ) :
    2 * (x ⬝ᵥ (A+E+K) *ᵥ y) ≤ budget r a s * (x ⬝ᵥ x + y ⬝ᵥ y) := by
  have hab : y ⬝ᵥ A *ᵥ x = x ⬝ᵥ A *ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Aᵀ = A from ha.symm.eq, dotProduct_comm]
  have h₁ := (abs_le.mp (ha.test (x+y))).2
  have h₂ := hp.dotProduct_mulVec_nonneg (x-y)
  have h₃ := hk.scaled hs hr (x-y) (x+y)
  have h₄ : 0 ≤ s^2/r * ((x-y) ⬝ᵥ (x-y)) :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  simp only [star_trivial, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub, hab, dotProduct_comm y x, skew_zero ht,
    skew_swap ht y x] at h₁ h₂ h₃ h₄
  rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, budget]
  linarith only [h₁,h₂,h₃,h₄,he.bilinear x y]

/-- Bilinear upper bound on a possibly nonsymmetric matrix. -/
def Control (A : Matrix ι ι ℝ) (r : ℝ) : Prop :=
  ∀ x y, 2 * (x ⬝ᵥ A *ᵥ y) ≤ r * (x ⬝ᵥ x + y ⬝ᵥ y)

lemma Control.action (h : Control A r) (hr : 0 < r) (v : ι → ℝ) :
    (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ r^2 * (v ⬝ᵥ v) := by
  have hh := h (A *ᵥ v) (r • v)
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ hr
  linarith only [hh]

variable [DecidableEq ι]

lemma Control.power (h : Control A r) (hr : 0 < r) (n : ℕ) (v : ι → ℝ) :
    (A ^ n *ᵥ v) ⬝ᵥ (A ^ n *ᵥ v) ≤ (r^n)^2 * (v ⬝ᵥ v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec, pow_succ' r, mul_pow, mul_assoc]
    exact (h.action hr _).trans (mul_le_mul_of_nonneg_left ih (sq_nonneg _))

lemma Control.entry (h : Control A r) (hr : 0 < r) (n : ℕ) (i j : ι) :
    |(A^n) i j| ≤ r^n := by
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  have he := h.power hr n (Pi.single j 1)
  rw [mulVec_single_one, dotProduct_single_one, Pi.single_eq_same, mul_one] at he
  rw [sq_abs, sq]
  exact le_trans (single_le_sum (f := fun a => ((A^n).col j) a * ((A^n).col j) a)
    (fun _ _ => mul_self_nonneg _) (mem_univ i)) he

def tilt (w : ι → ℝ) (A : Matrix ι ι ℝ) := Matrix.of fun i j ↦ exp (w i - w j) * A i j

def evenPart (w : ι → ℝ) (A : Matrix ι ι ℝ) :=
  Matrix.of fun i j ↦ (cosh (w i - w j)-1) * A i j

def oddPart (w : ι → ℝ) (A : Matrix ι ι ℝ) :=
  Matrix.of fun i j ↦ sinh (w i - w j) * A i j

omit [Fintype ι] [DecidableEq ι] in
lemma tilt_eq (w : ι → ℝ) :
    tilt w A = A + evenPart w A + oddPart w A := by
  ext i j
  simp only [tilt, evenPart, oddPart, Matrix.of_apply, Matrix.add_apply, cosh_eq, sinh_eq]
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma odd_skew (w : ι → ℝ) (ha : A.IsHermitian) : (oddPart w A)ᵀ = -oddPart w A := by
  have he : Aᵀ = A := ha.eq
  ext i j
  have he' : A j i = A i j := congrArg (fun M ↦ M i j) he
  simp only [oddPart, Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
  rw [← neg_sub, sinh_neg, he', neg_mul]

lemma tilt_pow (w : ι → ℝ) (A : Matrix ι ι ℝ) (n : ℕ) :
    tilt w A ^ n = tilt w (A^n) := by
  induction n with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [tilt,h]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    ext i j
    simp only [tilt, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_mul_mul_comm, ← exp_add, sub_add_sub_cancel]

/-- Entry estimate with a positive real weight ratio and geometric
decay in the length. The budget needs to be below one for summation. -/
theorem weighted (ha : Bound A r) (hp : A.PosSemidef) (hr : 0 < r)
    (w : ι → ℝ) (he : Rows (evenPart w A) a) (hk : Rows (oddPart w A) s)
    (ha' : 0 ≤ a) (hs : 0 < s) (n : ℕ) (i j : ι) :
    exp (w i - w j) * |(A^n) i j| ≤ budget r a s ^ n := by
  have h : Control (tilt w A) (budget r a s) := by
    rw [tilt_eq]
    exact bilinear ha hp hr he hk hs (odd_skew _ ha.symm)
  have he' := h.entry (by unfold budget; positivity) n i j
  rwa [tilt_pow, tilt, Matrix.of_apply, abs_mul, abs_of_pos (exp_pos _)] at he'

private lemma small_even {x : ℝ} (hx : 0 ≤ x) :
    |cosh x-1| ≤ x^2 * exp x := by
  have hn := exp_pos x
  have h₀ : 0 ≤ 1 - exp (-x) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have h₁ : 1 - exp (-x) ≤ x := by linarith only [add_one_le_exp (-x)]
  have he : cosh x-1 = (1-exp (-x))^2 * exp x / 2 := by
    rw [cosh_eq, exp_neg]
    field_simp
    ring
  rw [he, abs_of_nonneg (by positivity)]
  have hu := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀ h₁ 2) hn.le
  linarith only [hu, show 0 ≤ x^2 * exp x by positivity]

private lemma small_odd {x : ℝ} (hx : 0 ≤ x) :
    |sinh x| ≤ x * exp x := by
  have h₀ : 0 ≤ 1 - exp (-(2*x)) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have h₁ : 1 - exp (-(2*x)) ≤ 2*x := by linarith only [add_one_le_exp (-(2*x))]
  have he : sinh x = (1-exp (-(2*x))) * exp x / 2 := by
    rw [sinh_eq, sub_mul, one_mul, ← exp_add, show -(2*x)+x = -x by ring]
  rw [he, abs_of_nonneg (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h₁ (exp_pos x).le]

private lemma parts {x d z : ℝ} (hd : 0 ≤ d) (hz : 0 ≤ z)
    (hx : |x| ≤ z*d) : |cosh x-1| ≤ z^2 * ((1+d)^2 * exp (z*d)) ∧
        |sinh x| ≤ z * ((1+d)^2 * exp (z*d)) := by
  have h₁ : |cosh x-1| ≤ |x|^2 * exp |x| ∧ |sinh x| ≤ |x| * exp |x| := by
    have hh := And.intro (small_even (abs_nonneg x)) (small_odd (abs_nonneg x))
    rcases le_total 0 x with h|h
    · simpa only [abs_of_nonneg h] using hh
    · simpa only [abs_of_nonpos h, cosh_neg, sinh_neg, abs_neg] using hh
  have h₂ := exp_le_exp.mpr hx
  constructor
  · rw [← mul_assoc, ← mul_pow]
    exact h₁.1.trans (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _)
      (hx.trans (mul_le_mul_of_nonneg_left (by linarith) hz)) 2) h₂ (exp_pos _).le (by positivity))
  · rw [← mul_assoc]
    exact h₁.2.trans (mul_le_mul (hx.trans (mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg d]) hz)) h₂ (exp_pos _).le (by positivity))

omit [DecidableEq ι] in
lemma symmetric_rows (ha : A.IsHermitian) (D : ι → ι → ℝ)
    (hd : ∀ i j, D i j = D j i)
    (h : ∀ i, ∑ j, |A i j| * D i j ≤ s)
    {B : Matrix ι ι ℝ} (b : ℝ) (hb : 0 ≤ b)
    (ht : ∀ i j, |B i j| ≤ b * (|A i j| * D i j)) : Rows B (b*s) := by
  constructor
  · intro i
    refine (sum_le_sum (fun j _ ↦ ht i j)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h i) hb
  · intro j
    refine le_trans (b := ∑ i, b * (|A j i| * D j i)) (sum_le_sum fun i _ ↦ ?_) ?_
    · rw [hd j i, show A j i = A i j from congrArg (fun M ↦ M i j) (show Aᵀ = A from ha.eq)]
      exact ht i j
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h j) hb

/-- All indices may share the same position. In particular distance zero
between distinct matrix indices is allowed. -/
theorem spatial (ha : Bound A r) (hp : A.PosSemidef) (hr : 0 < r)
    (D : ι → ι → ℝ) (hd : ∀ i j, 0 ≤ D i j) (hs : ∀ i j, D i j = D j i)
    (h₀ : ∀ i, D i i = 0) (ht : ∀ i j k, |D i k - D j k| ≤ D i j)
    {z C : ℝ} (hz : 0 < z) (hc : 0 < C)
    (hrow : ∀ i, ∑ j, |A i j| * ((1+D i j)^2 * exp (z*D i j)) ≤ C)
    (n : ℕ) (i j : ι) :
    exp (z*D i j) * |(A^n) i j| ≤ (r + z^2 * (C + C^2 / r))^n := by
  let w (a : ι) := z * D a j
  let W (a b : ι) := (1+D a b)^2 * exp (z*D a b)
  have he (a b : ι) : W a b = W b a := by unfold W; rw [hs a b]
  have hw (a b : ι) : |w a - w b| ≤ z * D a b := by
    rw [show w a - w b = z * (D a j - D b j) by unfold w; ring, abs_mul, abs_of_pos hz]
    exact mul_le_mul_of_nonneg_left (ht a b j) hz.le
  have heven : Rows (evenPart w A) (z^2*C) := by
    refine symmetric_rows ha.symm W he hrow (z^2) (sq_nonneg z) fun a b ↦ ?_
    rw [evenPart, Matrix.of_apply, abs_mul, mul_comm |A a b|, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (parts (hd a b) hz.le (hw a b)).1 (abs_nonneg _)
  have hodd : Rows (oddPart w A) (z*C) := by
    refine symmetric_rows ha.symm W he hrow z hz.le fun a b ↦ ?_
    rw [oddPart, Matrix.of_apply, abs_mul, mul_comm |A a b|, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (parts (hd a b) hz.le (hw a b)).2 (abs_nonneg _)
  have h := weighted ha hp hr w heven hodd (by positivity) (by positivity) n i j
  rwa [show w i - w j = z*D i j by simp [w,h₀],
    show budget r (z^2*C) (z*C) = r + z^2*(C+C^2/r) by unfold budget; ring] at h

end Mettapedia.Analysis.WeightedMatrixPowers
