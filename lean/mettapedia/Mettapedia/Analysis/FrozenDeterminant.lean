import Mathlib.LinearAlgebra.Matrix.Block
import Mettapedia.Analysis.LocalizedLogDet

/-!
# Locality of the determinant cost of freezing coordinates

Setting coordinates aside omits every closed walk through those
coordinates. Start each omitted contribution at the first deleted row.
This controls the long walks by the number of frozen coordinates, with
no absolute matrix entry bound. It also makes the short contribution
identical for two environments agreeing in a finite collar.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.Analysis.LocalizedLogDet

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Finset ι)

/-- Projection away from the frozen coordinates. -/
def keep : Matrix ι ι ℝ := diagonal fun i => if i ∈ F then 0 else 1

/-- Zero extension of the remaining principal submatrix. -/
def active (X : Matrix ι ι ℝ) := keep F * X * keep F

lemma keep_idem : keep F * keep F = keep F := by
  ext i j
  simp only [keep, diagonal_mul, diagonal_apply]
  split_ifs <;> simp

lemma keep_energy (v : ι → ℝ) :
    (keep F *ᵥ v) ⬝ᵥ (keep F *ᵥ v) ≤ v ⬝ᵥ v := by
  apply sum_le_sum
  intro i _
  simp only [keep, mulVec_diagonal]
  split <;> simp [mul_self_nonneg]

variable {X Y : Matrix ι ι ℝ} {r : ℝ}

lemma Bound.active_bound (h : Bound X r) (hr : 0 ≤ r) : Bound (active F X) r := by
  have ht : (keep F)ᵀ = keep F := by simp [keep]
  constructor
  · simp only [IsHermitian, active, transpose_mul, conjTranspose_eq_transpose_of_trivial,
      ht, show Xᵀ = X from h.symm.eq, Matrix.mul_assoc]
  intro v
  have hv : v ᵥ* keep F = keep F *ᵥ v := by rw [← mulVec_transpose, ht]
  rw [active, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, hv, ← mulVec_mulVec]
  exact (h.test _).trans (mul_le_mul_of_nonneg_left (keep_energy F v) hr)

lemma keep_power (X : Matrix ι ι ℝ) (n : ℕ) :
    (keep F * X)^n * keep F = keep F * (active F X)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ' (active F X), Matrix.mul_assoc, ih,
        ← Matrix.mul_assoc _ (active F X), active, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, keep_idem]

lemma keep_trace (X : Matrix ι ι ℝ) (n : ℕ) :
    ((keep F * X)^(n+1)).trace = ((active F X)^(n+1)).trace := by
  have h := keep_power F X (n+1)
  have he : keep F * (active F X)^(n+1) = (active F X)^(n+1) := by
    rw [pow_succ', ← Matrix.mul_assoc, active, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, keep_idem]
  rw [he] at h
  rw [← h, trace_mul_comm]
  rw [pow_succ', ← Matrix.mul_assoc, ← Matrix.mul_assoc, keep_idem]

lemma frozen_trace (A : Matrix ι ι ℝ) :
    ((1-keep F) * A).trace = ∑ i ∈ F, A i i := by
  rw [Matrix.sub_mul, Matrix.one_mul, trace, ← sum_filter_of_ne (p := fun i => i ∈ F)]
  · simp only [filter_mem_eq_inter, univ_inter]
    apply sum_congr rfl
    intro i hi
    simp [keep, diagonal_mul, hi]
  · intro i _ h
    by_contra hn
    simp [keep, diagonal_mul, hn] at h

/-- The diagonal entry reads a closed walk rooted at a frozen site. -/
def rooted (X : Matrix ι ι ℝ) (k m : ℕ) (i : ι) :=
  (X^(k+1) * (keep F * X)^m) i i

def difference (X : Matrix ι ι ℝ) (k m : ℕ) :=
  ((keep F * X)^m * (X^k - (keep F * X)^k)).trace

lemma difference_succ (X : Matrix ι ι ℝ) (k m : ℕ) :
    difference F X (k+1) m = (∑ i ∈ F, rooted F X k m i) + difference F X k (m+1) := by
  have he : X^(k+1) - (keep F * X)^(k+1) =
      (1-keep F) * X^(k+1) + (keep F * X) * (X^k - (keep F * X)^k) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, pow_succ' X, pow_succ' (keep F * X),
      ← Matrix.mul_assoc]
    abel
  rw [difference, he, Matrix.mul_add, trace_add, difference, pow_succ _ m,
    Matrix.mul_assoc _ (keep F * X), ← Matrix.mul_assoc _ (1-keep F),
    trace_mul_cycle, trace_mul_cycle, Matrix.mul_assoc, frozen_trace]
  rfl

lemma Bound.rooted_le (h : Bound X r) (hr : 0 < r) (k m : ℕ) (i : ι) :
    |rooted F X k m i| ≤ r^(k+1+m) := by
  let v : ι → ℝ := Pi.single i 1
  have hu (j : ℕ) :
      ((keep F * X)^j *ᵥ v) ⬝ᵥ ((keep F * X)^j *ᵥ v) ≤ (r^j)^2 := by
    induction j with
    | zero =>
      rw [pow_zero, one_mulVec, pow_zero, one_pow, dotProduct_single_one]
      simp [v]
    | succ j ih =>
      rw [pow_succ', ← mulVec_mulVec, ← mulVec_mulVec, pow_succ' r, mul_pow]
      exact (keep_energy F _).trans ((h.action hr _).trans
        (mul_le_mul_of_nonneg_left ih (sq_nonneg _)))
  have he := (h.power hr (k+1) ((keep F * X)^m *ᵥ v)).trans
    (mul_le_mul_of_nonneg_left (hu m) (sq_nonneg _))
  rw [mulVec_mulVec, show v = Pi.single i 1 from rfl, mulVec_single_one,
    ← mul_pow, ← pow_add] at he
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, sq]
  exact le_trans (single_le_sum (f := fun a => ((X^(k+1) * (keep F * X)^m).col i) a *
    ((X^(k+1) * (keep F * X)^m).col i) a) (fun _ _ => mul_self_nonneg _) (mem_univ i)) he

lemma Bound.difference_le (h : Bound X r) (hr : 0 < r) (k m : ℕ) :
    |difference F X k m| ≤ k * (r^(k+m) * F.card) := by
  induction k generalizing m with
  | zero => simp [difference]
  | succ k ih =>
    rw [difference_succ]
    have he : |∑ i ∈ F, rooted F X k m i| ≤ r^(k+1+m) * F.card := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
        h.rooted_le F hr k m i).trans ?_)
      simp [mul_comm]
    refine (abs_add_le _ _).trans ((add_le_add he (ih (m+1))).trans ?_)
    rw [show k+(m+1) = k+1+m by omega, Nat.cast_succ]
    exact le_of_eq (by ring)

lemma closed_eq (X : Matrix ι ι ℝ) (k : ℕ) :
    closed X k - closed (active F X) k = difference F X (k+1) 0 / (k+1 : ℝ) := by
  rw [closed, closed, difference, pow_zero, Matrix.one_mul, trace_sub, keep_trace, sub_div]

lemma Bound.freeze_walk (h : Bound X r) (hr : 0 < r) (k : ℕ) :
    |closed X k - closed (active F X) k| ≤ r^(k+1) * F.card := by
  rw [closed_eq, abs_div, abs_of_pos (by positivity : 0 < (k+1 : ℝ))]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [mul_comm]
  simpa only [Nat.cast_add, Nat.cast_one, Nat.add_zero] using h.difference_le F hr (k+1) 0

/-- Volume-independent tail cost measured by the number of frozen coordinates. -/
theorem Bound.freeze_tail (h : Bound X r) (hr : 0 < r) (hr' : r < 1) (l : ℕ) :
    |tail X l - tail (active F X) l| ≤ (1-r)⁻¹ * r^(l+1) * F.card := by
  have hg := ((hasSum_geometric_of_lt_one hr.le hr').mul_right (r^(l+1))).mul_right (F.card : ℝ)
  rw [← Real.norm_eq_abs]
  refine ((h.series hr' l).sub ((h.active_bound F hr.le).series hr' l)).norm_le_of_bounded hg fun n => ?_
  simpa only [Real.norm_eq_abs, Nat.add_assoc, pow_add] using h.freeze_walk F hr (n+l)

/-- The two environments have the same rows reachable from the frozen set
before the last step. The layers need not be disjoint or minimal. -/
structure Collar (X Y : Matrix ι ι ℝ) (l : ℕ) where
  layer : ℕ → Set ι
  start : ∀ i ∈ F, i ∈ layer 0
  agree : ∀ a < l, ∀ i ∈ layer a, ∀ j, X i j = Y i j
  reach : ∀ a < l, ∀ i ∈ layer a, ∀ j, X i j ≠ 0 → j ∈ layer (a+1)

variable {F} {l : ℕ}

lemma Collar.walk (s : Collar F X Y l) (n m a : ℕ) (hl : n + m + a ≤ l)
    (i : ι) (hi : i ∈ s.layer a) (j : ι) :
    (X^n * (keep F * X)^m) i j = (Y^n * (keep F * Y)^m) i j := by
  induction n generalizing a i with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.one_mul]
    induction m generalizing a i with
    | zero => rw [pow_zero, pow_zero]
    | succ m ih =>
      rw [pow_succ', pow_succ' (keep F * Y), Matrix.mul_apply, Matrix.mul_apply]
      refine sum_congr rfl fun p _ => ?_
      have ha : a < l := by omega
      unfold keep at ih ⊢
      rw [diagonal_mul, diagonal_mul, ← s.agree a ha i hi p]
      by_cases hp : X i p = 0
      · simp [hp]
      rw [ih (a+1) (by omega) p (s.reach a ha i hi p hp)]
  | succ n ih =>
    rw [pow_succ', pow_succ' Y, Matrix.mul_assoc, Matrix.mul_assoc Y,
        Matrix.mul_apply, Matrix.mul_apply]
    refine sum_congr rfl fun p _ => ?_
    have ha : a < l := by omega
    rw [← s.agree a ha i hi p]
    by_cases hp : X i p = 0
    · simp [hp]
    rw [ih (a+1) (by omega) p (s.reach a ha i hi p hp)]

lemma Collar.difference_eq (s : Collar F X Y l) (k m : ℕ) (hl : k + m ≤ l) :
    difference F X k m = difference F Y k m := by
  induction k generalizing m with
  | zero => simp [difference]
  | succ k ih =>
    rw [difference_succ, difference_succ, ih (m+1) (by omega)]
    exact congrArg (· + difference F Y k (m+1)) (sum_congr rfl fun i hi =>
      s.walk (k+1) m 0 (by omega) i (s.start i hi) i)

/-- Change of log determinant when the frozen block is replaced by the
identity and its off-diagonal couplings are removed. -/
def shift (F : Finset ι) (X : Matrix ι ι ℝ) :=
  Real.log (1-active F X).det - Real.log (1-X).det

lemma shift_eq (F : Finset ι) (X : Matrix ι ι ℝ) (l : ℕ) :
    shift F X = (tail X l - tail (active F X) l) +
      ∑ k ∈ range l, difference F X (k+1) 0 / (k+1 : ℝ) := by
  simp_rw [← closed_eq]
  rw [shift, tail, tail, sum_sub_distrib]
  ring

/-- All changes outside the collar cost a geometric tail per frozen
coordinate. This includes changes of the ambient box by padding. -/
theorem Collar.compare (s : Collar F X Y l)
    (h : Bound X r) (h' : Bound Y r) (hr : 0 < r) (hr' : r < 1) :
    |shift F X - shift F Y| ≤ 2 * ((1-r)⁻¹ * r^(l+1) * F.card) := by
  have he : (∑ k ∈ range l, difference F X (k+1) 0 / (k+1 : ℝ)) =
      ∑ k ∈ range l, difference F Y (k+1) 0 / (k+1 : ℝ) := by
    refine sum_congr rfl fun k hk => ?_
    rw [s.difference_eq (k+1) 0 (by simpa using mem_range.mp hk)]
  rw [shift_eq F X l, shift_eq F Y l, he, add_sub_add_right_eq_sub, two_mul]
  exact (abs_sub _ _).trans (add_le_add (h.freeze_tail F hr hr' l) (h'.freeze_tail F hr hr' l))

private lemma scale_one (p : ι → Prop) [DecidablePred p] (d : ℝ) :
    (d • (1 : Matrix {i // p i} {i // p i} ℝ)).det = d ^ (univ.filter p).card := by
  rw [det_smul, det_one, mul_one, Fintype.card_subtype]

/-- Replacing the inactive precision by the scalar used in the expansion
restores the original dimension. -/
theorem frozen_det (F : Finset ι) (d : ℝ) (X : Matrix ι ι ℝ) (hd : 0 < d) :
    (d • (1-active F (step d X))).det =
      d^F.card * (X.toSquareBlockProp fun i => i ∉ F).det := by
  let A := d • (1-active F (step d X))
  have hA (i j : ι) :
      A i j = if i ∈ F ∨ j ∈ F then (d • (1 : Matrix ι ι ℝ)) i j else X i j := by
    by_cases hi : i ∈ F
    · simp [A, active, keep, mul_diagonal, diagonal_mul, hi]
    by_cases hj : j ∈ F
    · simp [A, active, keep, mul_diagonal, diagonal_mul, hj]
    simp [A, active, keep, mul_diagonal, diagonal_mul, hi, hj, step, hd.ne']
  have hz (i : ι) (hi : i ∉ F) (j : ι) (hj : j ∈ F) : A i j = 0 := by
    simp [hA, hj, show i ≠ j by rintro rfl; contradiction]
  have hf : A.toSquareBlockProp (fun i => i ∈ F) =
      d • (1 : Matrix {i // i ∈ F} {i // i ∈ F} ℝ) := by
    ext i j
    change A i j = _
    simp [hA, i.property, Matrix.one_apply]
  have he : A.toSquareBlockProp (fun i => i ∉ F) =
      X.toSquareBlockProp (fun i => i ∉ F) := by
    ext i j
    change A i j = X i j
    simp [hA, i.property, j.property]
  change A.det = _
  rw [twoBlockTriangular_det A (fun i => i ∈ F) hz, hf, he, scale_one (fun i => i ∈ F)]
  simp

/-- Exact defect of the active log determinant relative to the full one.
The scaling term counts real scalar coordinates. -/
theorem Window.shift_eq {c d : ℝ} (h : Window X c d) (hc : 0 < c) (hd : c < d)
    (F : Finset ι) :
    Real.log (X.toSquareBlockProp fun i => i ∉ F).det - Real.log X.det =
      shift F (step d X) - F.card * Real.log d := by
  have hd' := hc.trans hd
  have hact := (h.step_bound hd').active_bound F (sub_nonneg.mpr ((div_le_one hd').mpr hd.le))
  have hr : 1-c/d < 1 := sub_lt_self _ (by positivity)
  have he : 0 < (1-active F (step d X)).det := by
    rw [CovariantDeterminant.det_one_sub hact.symm]
    exact prod_pos fun i _ => sub_pos.mpr
      (((le_abs_self _).trans (hact.eigen i)).trans_lt hr)
  have hm := frozen_det F d X hd'
  rw [det_smul] at hm
  have hp := (mul_ne_zero (pow_ne_zero (Fintype.card ι) hd'.ne') he.ne')
  have hz : (X.toSquareBlockProp fun i => i ∉ F).det ≠ 0 :=
    right_ne_zero_of_mul (hm.symm.trans_ne hp)
  have hl := congrArg Real.log hm
  rw [Real.log_mul (by positivity) he.ne', Real.log_mul (by positivity) hz,
    Real.log_pow, Real.log_pow] at hl
  rw [shift, h.log_step hc hd', Real.log_pow, Real.log_inv]
  linarith only [hl]

end Mettapedia.Analysis.LocalizedLogDet
