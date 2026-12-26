import Mettapedia.Analysis.CovariantDeterminant

/-!
# Local changes of gapped real determinants

Compare two symmetric quadratic forms by their closed walks up to a
specified degree. Each term of the relative series has an insertion
of the matrix change. Estimating the insertion after cyclic permutation
gives a tail bound independent of the ambient dimension whenever the
absolute sum of the changed entries is bounded.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.Analysis.LocalizedLogDet

open Matrix Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Total cost of changed entries, including their multiplicities. -/
def total (A : Matrix ι κ ℝ) : ℝ := ∑ i, ∑ j, |A i j|

lemma total_nonneg (A : Matrix ι κ ℝ) : 0 ≤ total A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

/-- Two-sided Rayleigh bound on the matrix of a step. -/
structure Bound (X : Matrix ι ι ℝ) (r : ℝ) : Prop where
  symm : X.IsHermitian
  test : ∀ v, |v ⬝ᵥ (X *ᵥ v)| ≤ r * (v ⬝ᵥ v)

variable {X Y : Matrix ι ι ℝ} {r : ℝ}

/-- Polarize at the input and its image to bound the output energy. -/
lemma Bound.action (h : Bound X r) (hr : 0 < r) (v : ι → ℝ) :
    (X *ᵥ v) ⬝ᵥ (X *ᵥ v) ≤ r^2 * (v ⬝ᵥ v) := by
  have he : v ⬝ᵥ (X *ᵥ X *ᵥ v) = (X *ᵥ v) ⬝ᵥ (X *ᵥ v) := by
    have ht : Xᵀ = X := h.symm.eq
    rw [dotProduct_mulVec, ← mulVec_transpose, ht]
  have hp := (abs_le.mp (h.test (r • v + X *ᵥ v))).2
  have hm := (abs_le.mp (h.test (r • v - X *ᵥ v))).1
  simp only [mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_sub,
    add_dotProduct, sub_dotProduct, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, he] at hp hm
  apply le_of_mul_le_mul_left _ hr
  linarith only [hp, hm]

variable [DecidableEq ι]

lemma Bound.power (h : Bound X r) (hr : 0 < r) (n : ℕ) (v : ι → ℝ) :
    (X ^ n *ᵥ v) ⬝ᵥ (X ^ n *ᵥ v) ≤ (r^n)^2 * (v ⬝ᵥ v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec, pow_succ' r, mul_pow, mul_assoc]
    exact (h.action hr _).trans (mul_le_mul_of_nonneg_left ih (sq_nonneg _))

lemma Bound.entry (h : Bound X r) (h' : Bound Y r) (hr : 0 < r)
    (n m : ℕ) (i j : ι) : |(X^n * Y^m) i j| ≤ r^(n+m) := by
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  have he := (h.power hr n (Y^m *ᵥ Pi.single j 1)).trans
    (mul_le_mul_of_nonneg_left (h'.power hr m (Pi.single j 1)) (sq_nonneg _))
  rw [mulVec_mulVec, mulVec_single_one, dotProduct_single_one, Pi.single_eq_same,
    mul_one, ← mul_pow, ← pow_add] at he
  rw [sq_abs, sq]
  exact le_trans (single_le_sum (f := fun a => ((X^n * Y^m).col j) a * ((X^n * Y^m).col j) a)
    (fun _ _ => mul_self_nonneg _) (mem_univ i)) he

lemma Bound.eigen (h : Bound X r) (i : ι) : |h.symm.eigenvalues i| ≤ r := by
  have hnorm := (h.symm.eigenvectorBasis i).norm_sq_eq
  rw [h.symm.eigenvectorBasis.orthonormal.norm_eq_one i, one_pow] at hnorm
  simp only [Real.norm_eq_abs, sq_abs] at hnorm
  simp only [sq] at hnorm
  have ha := h.test (h.symm.eigenvectorBasis i).ofLp
  rw [h.symm.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul, dotProduct,
    ← hnorm, mul_one, mul_one] at ha
  exact ha


omit [DecidableEq ι] in
lemma insertion (D A : Matrix ι ι ℝ) (h : ∀ i j, |A i j| ≤ r) :
    |(D * A).trace| ≤ r * total D := by
  simp only [trace, diag_apply, Matrix.mul_apply, total, Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h j i) (abs_nonneg _)

lemma Bound.insert (h : Bound X r) (h' : Bound Y r) (hr : 0 < r)
    (n m : ℕ) :
    |(Y^m * (X-Y) * X^n).trace| ≤ r^(n+m) * total (X-Y) := by
  rw [trace_mul_cycle, trace_mul_comm]
  exact insertion _ _ (h.entry h' hr n m)

/-- Noncommutative telescoping with a position for each insertion. -/
lemma Bound.walk (h : Bound X r) (h' : Bound Y r) (hr : 0 < r)
    (k m : ℕ) :
    |(Y^m * (X^(k+1) - Y^(k+1))).trace| ≤ (k+1 : ℝ) * (r^(k+m) * total (X-Y)) := by
  induction k generalizing m with
  | zero => simpa using h.insert h' hr 0 m
  | succ k ih =>
    have he : Y^m * (X^(k+1+1) - Y^(k+1+1)) =
        Y^m * (X-Y) * X^(k+1) + Y^(m+1) * (X^(k+1) - Y^(k+1)) := by
      rw [pow_succ' X (k+1), pow_succ' Y (k+1), pow_succ Y m]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    rw [he, trace_add]
    refine (abs_add_le _ _).trans ((add_le_add (h.insert h' hr (k+1) m) (ih (m+1))).trans ?_)
    rw [show k+(m+1) = k+1+m by omega, Nat.cast_succ]
    exact le_of_eq (by ring)

/-- Term of the logarithmic series with its sign reversed. -/
def closed (X : Matrix ι ι ℝ) (k : ℕ) : ℝ := (X^(k+1)).trace / (k+1 : ℝ)

lemma Bound.closed_le (h : Bound X r) (h' : Bound Y r) (hr : 0 < r) (k : ℕ) :
    |closed X k - closed Y k| ≤ r^k * total (X-Y) := by
  have he := h.walk h' hr k 0
  rw [Nat.add_zero, pow_zero, Matrix.one_mul, trace_sub, mul_comm] at he
  rw [closed, closed, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < (k+1 : ℝ))]
  exact (div_le_iff₀ (by positivity)).mpr he

/-- Cost of all walks beyond degree `l`. -/
def tail (X : Matrix ι ι ℝ) (l : ℕ) : ℝ :=
  -Real.log (1-X).det - ∑ k ∈ range l, closed X k

lemma Bound.series (h : Bound X r) (hr' : r < 1) (l : ℕ) :
    HasSum (fun n => closed X (n+l)) (tail X l) := by
  apply (hasSum_nat_add_iff' (f := closed X) l).mpr
  exact CovariantDeterminant.log_series h.symm fun i => (h.eigen i).trans_lt hr'

theorem Bound.tail_le (h : Bound X r) (h' : Bound Y r) (hr : 0 < r) (hr' : r < 1)
    (l : ℕ) :
    |tail X l - tail Y l| ≤ (1-r)⁻¹ * r^l * total (X-Y) := by
  have hg := ((hasSum_geometric_of_lt_one hr.le hr').mul_right (r^l)).mul_right (total (X-Y))
  rw [← Real.norm_eq_abs]
  refine ((h.series hr' l).sub (h'.series hr' l)).norm_le_of_bounded hg fun n => ?_
  simpa only [Real.norm_eq_abs, pow_add] using h.closed_le h' hr (n+l)

/-- Bounds on the unscaled precision, before any choice of cutoff. -/
structure Window (X : Matrix ι ι ℝ) (c d : ℝ) : Prop where
  symm : X.IsHermitian
  lower : ∀ v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (X *ᵥ v)
  upper : ∀ v, v ⬝ᵥ (X *ᵥ v) ≤ d * (v ⬝ᵥ v)

variable {c d : ℝ}

/-- The expansion parameter of the matrix logarithm. -/
def step (d : ℝ) (X : Matrix ι ι ℝ) := 1 - d⁻¹ • X

theorem Window.step_bound (h : Window X c d) (hd : 0 < d) :
    Bound (step d X) (1-c/d) := by
  constructor
  · simp [IsHermitian, step, show Xᵀ = X from h.symm.eq]
  intro v
  rw [step, sub_mulVec, one_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, abs_of_nonneg (sub_nonneg.mpr ((inv_mul_le_iff₀ hd).mpr (h.upper v)))]
  rw [sub_mul, one_mul, div_eq_inv_mul, mul_assoc]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (h.lower v) (by positivity)) _

omit [DecidableEq ι] in
lemma total_smul (t : ℝ) (A : Matrix ι κ ℝ) : total (t • A) = |t| * total A := by
  simp only [total, Matrix.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

lemma total_step (hd : 0 < d) : total (step d X - step d Y) = d⁻¹ * total (X-Y) := by
  have he : step d X - step d Y = (-d⁻¹) • (X-Y) := by
    rw [step, step, neg_smul, smul_sub]
    abel
  rw [he, total_smul, abs_neg, abs_of_pos (by positivity)]

lemma Window.det_pos (h : Window X c d) (hc : 0 < c) : 0 < X.det := by
  apply Matrix.PosDef.det_pos
  refine Matrix.PosDef.of_dotProduct_mulVec_pos h.symm ?_
  intro v hv
  have hz : 0 < v ⬝ᵥ v := lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _)
    (Ne.symm (mt dotProduct_self_eq_zero.mp hv))
  simpa using (mul_pos hc hz).trans_le (h.lower v)

lemma Window.log_step (h : Window X c d) (hc : 0 < c) (hd : 0 < d) :
    Real.log (1-step d X).det =
      Real.log (d⁻¹ ^ Fintype.card ι) + Real.log X.det := by
  rw [step, sub_sub_cancel, det_smul, Real.log_mul (by positivity) (h.det_pos hc).ne']

/-- Relative determinant with all short closed walks retained.
Both the summable error and its degree-zero specialization only charge
the change of the precision. -/
theorem Window.compare (h : Window X c d) (h' : Window Y c d)
    (hc : 0 < c) (hd : c < d) (l : ℕ) :
    |Real.log X.det - Real.log Y.det + ∑ k ∈ range l,
      (closed (step d X) k - closed (step d Y) k)| ≤
        (1-c/d)^l * c⁻¹ * total (X-Y) := by
  have hd' := hc.trans hd
  have hr : 0 < 1-c/d := sub_pos.mpr ((div_lt_one hd').mpr hd)
  have hr' : 1-c/d < 1 := sub_lt_self _ (by positivity)
  have hb := (h.step_bound hd').tail_le (h'.step_bound hd') hr hr' l
  rw [tail, tail, h.log_step hc hd', h'.log_step hc hd', total_step hd'] at hb
  rw [sum_sub_distrib, ← abs_neg]
  convert hb using 1
  · congr 1
    ring
  · rw [sub_sub_cancel]
    field_simp

theorem Window.logdet (h : Window X c d) (h' : Window Y c d)
    (hc : 0 < c) (hd : c < d) :
    |Real.log X.det - Real.log Y.det| ≤ c⁻¹ * total (X-Y) := by
  simpa using h.compare h' hc hd 0


omit [DecidableEq ι] in
lemma total_add (A B : Matrix ι κ ℝ) : total (A+B) ≤ total A + total B := by
  simp only [total, ← Finset.sum_add_distrib, Matrix.add_apply]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => abs_add_le _ _

omit [DecidableEq ι] in
lemma total_product (A B : Matrix κ ι ℝ) :
    total (Aᵀ * B) ≤ ∑ k, (∑ i, |A k i|) * (∑ j, |B k j|) := by
  calc
    _ ≤ ∑ i, ∑ j, ∑ k, |A k i * B k j| :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
    _ = ∑ i, ∑ k, ∑ j, |A k i| * |B k j| := by
      simp only [abs_mul]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]

omit [DecidableEq ι] in
/-- Row changes of a rectangular array of stencils. Zero rows may be
used to align two charts with different lists of measurements. -/
theorem total_gram (A B : Matrix κ ι ℝ) :
    total (Aᵀ * A - Bᵀ * B) ≤
      ∑ k, (∑ i, |A k i - B k i|) * ((∑ j, |A k j|) + ∑ j, |B k j|) := by
  have he : Aᵀ * A - Bᵀ * B = (A-B)ᵀ * A + Bᵀ * (A-B) := by
    rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [he]
  refine (total_add _ _).trans ((add_le_add (total_product _ _) (total_product _ _)).trans ?_)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [Matrix.sub_apply, mul_add]
  rw [mul_comm _ (∑ j, |B i j|)]

end Mettapedia.Analysis.LocalizedLogDet
