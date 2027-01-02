import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Determinant comparison for transport on a finite graph

A walk with contractions on a Euclidean space at each vertex is dominated by
the scalar walk. For a strict symmetric walk this gives a nonnegative defect
in each term of the logarithmic determinant. Both the dimension of the fiber
and the number of vertices are arbitrary.
-/

noncomputable section
set_option autoImplicit false

open Matrix Finset

namespace Mettapedia.Analysis.CovariantDeterminant

section Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

lemma trace_power (h : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace = ∑ i, h.eigenvalues i ^ k := by
  conv_lhs => rw [h.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
    trace_mul_cycle, h.eigenvectorUnitary.property.1, one_mul]
  simp [diagonal_pow, trace_diagonal]

lemma det_one_sub (h : A.IsHermitian) :
    (1 - A).det = ∏ i, (1 - h.eigenvalues i) := by
  let e := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) h.eigenvectorUnitary
  have he (B : Matrix ι ι ℝ) : (e B).det = B.det := by
    change ((h.eigenvectorUnitary : Matrix ι ι ℝ) * B * star (h.eigenvectorUnitary : Matrix ι ι ℝ)).det = _
    rw [det_mul, det_mul, mul_comm, ← mul_assoc, ← det_mul,
      h.eigenvectorUnitary.property.1, det_one, one_mul]
  have hid : 1 - A = e (1 - diagonal h.eigenvalues) := by
    rw [map_sub, map_one]
    congr 1
    simpa [e] using h.spectral_theorem
  rw [hid, he, ← diagonal_one, diagonal_sub, det_diagonal]

theorem log_series (h : A.IsHermitian) (he : ∀ i, |h.eigenvalues i| < 1) :
    HasSum (fun k : ℕ => (A ^ (k+1)).trace / (k+1 : ℝ)) (-Real.log (1 - A).det) := by
  rw [det_one_sub h, Real.log_prod (fun i _ =>
    (sub_pos.mpr ((le_abs_self _).trans_lt (he i))).ne'), ← Finset.sum_neg_distrib]
  simp_rw [trace_power h, Finset.sum_div]
  exact hasSum_sum fun i _ => Real.hasSum_pow_div_log_of_abs_lt_one (he i)

theorem det_le_exp_trace (h : A.PosSemidef) :
    A.det ≤ Real.exp (A.trace - Fintype.card ι) := by
  rw [h.isHermitian.det_eq_prod_eigenvalues, h.isHermitian.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [show (Fintype.card ι : ℝ) = ∑ _ : ι, (1 : ℝ) by simp,
    ← sum_sub_distrib, Real.exp_sum]
  exact prod_le_prod₀ (fun i _ => h.eigenvalues_nonneg i) fun i _ => by
    simpa using Real.add_one_le_exp (h.isHermitian.eigenvalues i - 1)

end Spectral

section Comparison

variable {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq X] [DecidableEq ι]
    {A : Matrix (X × ι) (X × ι) ℝ} {P : Matrix X X ℝ}

/-- Euclidean norm of each fiber, viewed as a scalar function on vertices. -/
def lengths (v : X × ι → ℝ) (x : X) : ℝ :=
  ‖(WithLp.toLp 2 (fun i => v (x,i)) : EuclideanSpace ℝ ι)‖

/-- Domination for a single step on every input vector. -/
def Dominated (A : Matrix (X × ι) (X × ι) ℝ) (P : Matrix X X ℝ) : Prop :=
  ∀ v x, lengths (A *ᵥ v) x ≤ (P *ᵥ lengths v) x

lemma Dominated.power (h : Dominated A P) (hP : ∀ i j, 0 ≤ P i j) (k : ℕ) :
    Dominated (A ^ k) (P ^ k) := by
  induction k with
  | zero => intro v x; simp
  | succ k ih =>
    intro v x
    rw [pow_succ', pow_succ' P, ← mulVec_mulVec, ← mulVec_mulVec]
    refine (h _ _).trans ?_
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih v y) (hP x y)

omit [Fintype X] in
private lemma lengths_single (x : X) (i : ι) :
    lengths (Pi.single (x,i) 1) = Pi.single x 1 := by
  funext y
  by_cases h : y = x
  · subst y
    have hu : (WithLp.toLp 2 (fun j => (Pi.single (x,i) 1 : X × ι → ℝ) (x,j)) :
        EuclideanSpace ℝ ι) = EuclideanSpace.single i 1 := by
      ext j
      simp [Pi.single_apply]
    rw [lengths, hu, PiLp.norm_single]
    simp
  · have hu : (fun j => (Pi.single (x,i) 1 : X × ι → ℝ) (y,j)) = (0 : ι → ℝ) := by
      ext j
      simp [h]
    rw [lengths, hu]
    simp [h]

lemma Dominated.entry (h : Dominated A P) (x y : X) (i j : ι) :
    |A (x,i) (y,j)| ≤ P x y := by
  have hh := h (Pi.single (y,j) 1) x
  rw [lengths_single, mulVec_single, mulVec_single] at hh
  have he (v : X × ι → ℝ) : |v (x,i)| ≤ lengths v x := by
    exact PiLp.norm_apply_le (WithLp.toLp 2 (fun k => v (x,k)) : EuclideanSpace ℝ ι) i
  simpa [col] using (he _).trans hh

theorem Dominated.trace_le (h : Dominated A P) :
    A.trace ≤ Fintype.card ι * P.trace := by
  simp only [Matrix.trace, diag_apply, Fintype.sum_prod_type, Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  simpa using sum_le_sum (s := univ) (fun i _ =>
    (le_abs_self _).trans (h.entry x x i i))

omit [DecidableEq X] in
private lemma strict_of_subinvariant (hP : ∀ i j, 0 ≤ P i j)
    (hr : ∀ i, ∑ j, P i j < 1) (w : X → ℝ) (hw : ∃ i, 0 < w i)
    {r : ℝ} (h : ∀ i, r * w i ≤ (P *ᵥ w) i) : r < 1 := by
  obtain ⟨i,hi⟩ := hw
  obtain ⟨j,_,hj⟩ := exists_max_image univ w ⟨i, mem_univ _⟩
  have hwj := hi.trans_le (hj i (mem_univ i))
  refine lt_of_mul_lt_mul_right ?_ hwj.le
  calc
    _ ≤ _ := h j
    _ ≤ ∑ k, P j k * w j :=
      sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hj k hk) (hP j k)
    _ < _ := by rw [← sum_mul]; exact mul_lt_mul_of_pos_right (hr j) hwj

private lemma eigen_strict (hP : ∀ i j, 0 ≤ P i j)
    (hr : ∀ i, ∑ j, P i j < 1) (hp : P.IsHermitian) (j : X) :
    |hp.eigenvalues j| < 1 := by
  let v := (hp.eigenvectorBasis j).ofLp
  have hv : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (hp.eigenvectorBasis.orthonormal.ne_zero j)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  refine strict_of_subinvariant hP hr (fun k => |v k|) ⟨i, abs_pos.mpr hi⟩ fun x => ?_
  have he : P *ᵥ v = hp.eigenvalues j • v := hp.mulVec_eigenvectorBasis j
  rw [← abs_mul, ← smul_eq_mul, ← Pi.smul_apply, ← he]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => by
    rw [abs_mul, abs_of_nonneg (hP x k)])

lemma Dominated.eigen_strict (h : Dominated A P) (hP : ∀ i j, 0 ≤ P i j)
    (hr : ∀ i, ∑ j, P i j < 1) (ha : A.IsHermitian) (j : X × ι) :
    |ha.eigenvalues j| < 1 := by
  let v := (ha.eigenvectorBasis j).ofLp
  have hv : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (ha.eigenvectorBasis.orthonormal.ne_zero j)
  obtain ⟨⟨x,i⟩,hi⟩ := Function.ne_iff.mp hv
  have he : A *ᵥ v = ha.eigenvalues j • v := ha.mulVec_eigenvectorBasis j
  have hc : |v (x,i)| ≤ lengths v x :=
    PiLp.norm_apply_le (WithLp.toLp 2 (fun k => v (x,k)) : EuclideanSpace ℝ ι) i
  refine strict_of_subinvariant hP hr (lengths v) ⟨x, (abs_pos.mpr hi).trans_le hc⟩ fun y => ?_
  have hl := h v y
  rw [he] at hl
  change ‖ha.eigenvalues j •
    (WithLp.toLp 2 (fun i => v (y,i)) : EuclideanSpace ℝ ι)‖ ≤ _ at hl
  rwa [norm_smul, Real.norm_eq_abs] at hl

/-- The gap is a convergent sum of nonnegative contributions, one for
each possible positive length of a closed walk. -/
theorem log_defect (h : Dominated A P) (hP : ∀ i j, 0 ≤ P i j)
    (hr : ∀ i, ∑ j, P i j < 1) (hp : P.IsHermitian) (ha : A.IsHermitian) :
    HasSum (fun k : ℕ =>
      (Fintype.card ι * (P ^ (k+1)).trace - (A ^ (k+1)).trace) / (k+1 : ℝ))
      (Real.log (1 - A).det - Fintype.card ι * Real.log (1 - P).det) := by
  have hh := ((log_series hp (eigen_strict hP hr hp)).mul_left (Fintype.card ι : ℝ)).sub
    (log_series ha (h.eigen_strict hP hr ha))
  simpa only [sub_div, mul_div_assoc, mul_neg, neg_sub_neg]
    using hh

theorem finite_defect_le (h : Dominated A P) (hP : ∀ i j, 0 ≤ P i j)
    (hr : ∀ i, ∑ j, P i j < 1) (hp : P.IsHermitian) (ha : A.IsHermitian)
    (s : Finset ℕ) :
    ∑ k ∈ s, (Fintype.card ι * (P ^ (k+1)).trace - (A ^ (k+1)).trace) / (k+1 : ℝ) ≤
      Real.log (1 - A).det - Fintype.card ι * Real.log (1 - P).det := by
  have ht := log_defect h hP hr hp ha
  rw [← ht.tsum_eq]
  apply ht.summable.sum_le_tsum
  intro k _
  exact div_nonneg (sub_nonneg.mpr (h.power hP _).trace_le) (by positivity)

lemma rescale_log {N : Type*} [Fintype N] [DecidableEq N] {B : Matrix N N ℝ}
    {t : ℝ} (ht : 0 < t) (h : (t⁻¹ • B).IsHermitian) (he : ∀ i, |h.eigenvalues i| < 1) :
    Real.log (t • (1 : Matrix N N ℝ) - B).det =
      Fintype.card N * Real.log t + Real.log (1 - t⁻¹ • B).det := by
  have hp : 0 < (1 - t⁻¹ • B).det := by
    rw [det_one_sub h]
    exact prod_pos fun i _ => sub_pos.mpr ((le_abs_self _).trans_lt (he i))
  rw [show t • (1 : Matrix N N ℝ) - B = t • (1 - t⁻¹ • B) by
        rw [smul_sub, smul_inv_smul₀ ht.ne'], det_smul,
    Real.log_mul (pow_ne_zero _ ht.ne') hp.ne', Real.log_pow]

/-- Every length gives a lower bound for the unnormalized log determinant
difference at the same regulator. -/
theorem length_le (h : Dominated A P) (hP : ∀ i j, 0 ≤ P i j)
    {t : ℝ} (ht : 0 < t) (hr : ∀ i, ∑ j, P i j < t)
    (hp : P.IsHermitian) (ha : A.IsHermitian) (k : ℕ) :
    t⁻¹ ^ (k+1) * (Fintype.card ι * (P ^ (k+1)).trace - (A ^ (k+1)).trace) /
      (k+1 : ℝ) ≤ Real.log (t • 1 - A).det -
        Fintype.card ι * Real.log (t • 1 - P).det := by
  have ha' := ha.smul (isSelfAdjoint_iff.mpr (star_trivial (t⁻¹)))
  have hp' := hp.smul (isSelfAdjoint_iff.mpr (star_trivial (t⁻¹)))
  have hh : Dominated (t⁻¹ • A) (t⁻¹ • P) := by
    intro v x
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec]
    change ‖t⁻¹ • (WithLp.toLp 2 (fun i => (A *ᵥ v) (x,i)) : EuclideanSpace ℝ ι)‖ ≤
      t⁻¹ * ((P *ᵥ lengths v) x)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ht.le)]
    exact mul_le_mul_of_nonneg_left (h v x) (inv_nonneg.mpr ht.le)
  have hn : ∀ i j, 0 ≤ (t⁻¹ • P) i j :=
    fun i j => mul_nonneg (inv_nonneg.mpr ht.le) (hP i j)
  have hr' : ∀ i, ∑ j, (t⁻¹ • P) i j < 1 := by
    intro i
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [inv_mul_lt_iff₀ ht, mul_one]
    exact hr i
  have hd := finite_defect_le hh hn hr' hp' ha' {k}
  rw [rescale_log ht ha' (hh.eigen_strict hn hr' ha'),
    rescale_log ht hp' (eigen_strict hn hr' hp'), Fintype.card_prod, Nat.cast_mul]
  rw [sum_singleton, smul_pow, smul_pow, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul] at hd
  convert hd using 1 <;> ring

theorem diamagnetic (h : Dominated A P) (hP : ∀ i j, 0 ≤ P i j)
    (hr : ∀ i, ∑ j, P i j < 1) (hp : P.IsHermitian) (ha : A.IsHermitian) :
    Fintype.card ι * Real.log (1 - P).det ≤ Real.log (1 - A).det := by
  simpa only [sum_empty, sub_nonneg] using finite_defect_le h hP hr hp ha ∅

omit [DecidableEq X] [DecidableEq ι] in
theorem dominated_of_parallel (hP : ∀ i j, 0 ≤ P i j)
    (U : X → X → EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (hu : ∀ (v : X × ι → ℝ) x i, (A *ᵥ v) (x,i) =
      ∑ y, P x y * U x y (WithLp.toLp 2 fun j => v (y,j)) i) :
    Dominated A P := by
  intro v x
  let w (y : X) : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => v (y,i))
  have he : (WithLp.toLp 2 (fun i => (A *ᵥ v) (x,i)) : EuclideanSpace ℝ ι) =
      ∑ y, P x y • U x y (w y) := by
    ext i
    simp [hu, w]
  rw [lengths, he]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hP x y), LinearIsometryEquiv.norm_map]
  exact le_rfl

end Comparison

section Gauge

variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J]

private lemma shift_det (A : Matrix ι ι ℝ) (h : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    A.det ≤ (A + c • 1).det ∧ c ^ Fintype.card ι ≤ (A + c • 1).det := by
  let e := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) h.1.eigenvectorUnitary
  have he (B : Matrix ι ι ℝ) : (e B).det = B.det := by
    unfold e
    rw [Unitary.conjStarAlgAut_apply, det_mul, det_mul, mul_comm, ← mul_assoc, ← det_mul,
      h.1.eigenvectorUnitary.property.1, det_one, one_mul]
  have hid : A + c • 1 = e (diagonal h.1.eigenvalues + c • 1) := by
    rw [map_add, map_smul, map_one]
    congr 1
    simpa [e] using h.1.spectral_theorem
  rw [hid, he, ← diagonal_one, ← diagonal_smul, diagonal_add, det_diagonal,
    h.1.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq, Pi.smul_apply, smul_eq_mul, mul_one]
  constructor
  · exact prod_le_prod₀ (fun i _ => h.eigenvalues_nonneg i) fun i _ => le_add_of_nonneg_right hc
  · simpa using (prod_le_prod₀ (s := univ) (f := fun _ : ι => c)
      (g := fun i => h.1.eigenvalues i + c) (fun _ _ => hc)
      fun i _ => le_add_of_nonneg_left (h.eigenvalues_nonneg i))

/-- The regulator pays only for the number of omitted site modes. -/
theorem compression {G : Matrix ι ι ℝ} {B : Matrix ι J ℝ} {D : Matrix J J ℝ}
    (hG : G.PosDef) (h : (fromBlocks G B Bᴴ D).PosSemidef)
    {c : ℝ} (hc : 0 < c) :
    G.det * c ^ Fintype.card J ≤ (fromBlocks G B Bᴴ D + c • 1).det := by
  have hg : (G + c • 1).PosDef := hG.add_posSemidef (PosSemidef.one.smul hc.le)
  let := hg.isUnit.invertible
  have hm : (fromBlocks (G + c • 1) B Bᴴ D).PosSemidef := by
    have hh : (fromBlocks (c • (1 : Matrix ι ι ℝ)) (0 : Matrix ι J ℝ) 0 0).PosSemidef := by
      have hh' : fromBlocks (c • (1 : Matrix ι ι ℝ)) (0 : Matrix ι J ℝ) 0 0 =
          diagonal (Sum.elim (fun _ => c) (fun _ => 0)) := by
        ext (i | j) (k | l) <;> simp [Matrix.one_apply, diagonal_apply]
      rw [hh']
      apply posSemidef_diagonal_iff.mpr
      rintro (i|j) <;> simp [hc.le]
    simpa [fromBlocks_add] using h.add hh
  have hs := (PosDef.fromBlocks₁₁ B D hg).mp hm
  rw [← fromBlocks_one, fromBlocks_smul, fromBlocks_add, smul_zero, smul_zero, add_zero,
      add_zero, det_fromBlocks₁₁, invOf_eq_nonsing_inv, add_sub_right_comm]
  exact mul_le_mul (shift_det G hG.posSemidef hc.le).1 (shift_det _ hs hc.le).2
    (by positivity) hg.det_pos.le

end Gauge

section Volume

variable {N U : Type*} [Fintype N] [Fintype U] [DecidableEq N] [DecidableEq U]

/-- Pull four copies of the site metric into a common set of column indices. -/
def four (M : Matrix N N ℝ) (e : U ≃ (N × Fin 4)) : Matrix U U ℝ :=
  (blockDiagonal fun _ : Fin 4 => M).submatrix e e

@[simp] lemma det_four (M : Matrix N N ℝ) (e : U ≃ (N × Fin 4)) :
    (four M e).det = M.det ^ 4 := by
  rw [four, det_submatrix_equiv_self, det_blockDiagonal]
  simp

omit [DecidableEq U] [DecidableEq N] [Fintype U] in
lemma four_pos {M : Matrix N N ℝ} (h : M.PosSemidef) (e : U ≃ (N × Fin 4)) :
    (four M e).PosSemidef := by
  refine PosSemidef.submatrix ?_ e
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · rw [IsHermitian, blockDiagonal_conjTranspose, h.1.eq]
  intro x
  have hp := sum_nonneg (s := (univ : Finset (Fin 4))) (fun i _ =>
    h.dotProduct_mulVec_nonneg (fun j => x (j,i)))
  simp [dotProduct, mulVec, Fintype.sum_prod_type, blockDiagonal_apply] at hp ⊢
  rwa [sum_comm]

/-- Trace bound for the logarithmic volume of a set of columns. -/
theorem gram_log_le {M : Matrix N N ℝ} (hm : M.PosDef) (e : U ≃ (N × Fin 4))
    {Z : Matrix U U ℝ} (hz : Z.det ≠ 0) :
    2 * Real.log Z.det + 4 * Real.log M.det ≤
      (Zᴴ * four M e * Z).trace - Fintype.card U := by
  have hg := (four_pos hm.posSemidef e).conjTranspose_mul_mul_same Z
  have hd : (Zᴴ * four M e * Z).det = Z.det * M.det^4 * Z.det := by
    rw [det_mul, det_mul, det_conjTranspose, det_four, star_trivial]
  have h := det_le_exp_trace hg
  rw [hd, show Z.det * M.det^4 * Z.det = Z.det^2 * M.det^4 by ring] at h
  have hp : 0 < Z.det^2 * M.det^4 := mul_pos (sq_pos_of_ne_zero hz) (pow_pos hm.det_pos _)
  have he := Real.log_le_log hp h
  rw [Real.log_exp, Real.log_mul (pow_ne_zero _ hz) (pow_ne_zero _ hm.det_pos.ne'),
    Real.log_pow, Real.log_pow] at he
  norm_num at he
  exact he

end Volume

section Cancellation

variable {V G L R : Type*} [Fintype V] [Fintype G] [Fintype L] [Fintype R]
    [DecidableEq V] [DecidableEq G] [DecidableEq L] [DecidableEq R]

/-- Normalize the field and gauge columns. The off-diagonal term allows a
gauge correction to be added to each field column. -/
def normalize (F : Matrix V V ℝ) (Q : Matrix G G ℝ) (C : Matrix (G ⊕ R) V ℝ) :
    Matrix (V ⊕ G ⊕ R) (V ⊕ G ⊕ R) ℝ :=
  fromBlocks F 0 C (fromBlocks Q 0 0 1)

/-- The log Jacobian minus half the log determinant of the field Hessian
is bounded by the negative log determinant of the full regulated site
operator. The only other costs are the trace excess and the missing modes. -/
theorem cancel {H : Matrix G G ℝ} {B : Matrix G L ℝ} {D : Matrix L L ℝ}
    (hH : H.PosDef) (h : (fromBlocks H B Bᴴ D).PosSemidef)
    {c : ℝ} (hc : 0 < c)
    {A F : Matrix V V ℝ} (hA : Fᴴ * A * F = 1)
    {Q : Matrix G G ℝ} (hQ : H * Q = 1)
    (C : Matrix (G ⊕ R) V ℝ)
    (e : (V ⊕ G ⊕ R) ≃ ((G ⊕ L) × Fin 4))
    {J : Matrix (V ⊕ G ⊕ R) (V ⊕ G ⊕ R) ℝ} (hj : J.det ≠ 0) :
    let M := fromBlocks H B Bᴴ D + c • 1
    let Z := J * normalize F Q C
    Real.log |J.det| - Real.log A.det / 2 ≤
      -Real.log M.det - Fintype.card L * Real.log c +
        ((Zᴴ * four M e * Z).trace - Fintype.card (V ⊕ G ⊕ R)) / 2 := by
  let M := fromBlocks H B Bᴴ D + c • 1
  let Z := J * normalize F Q C
  have hm : M.PosDef := by
    unfold M
    rw [add_comm]
    exact (PosDef.one.smul hc).add_posSemidef h
  have hf := congrArg Matrix.det hA
  have hq := congrArg Matrix.det hQ
  rw [det_mul, det_mul, det_conjTranspose, star_trivial, det_one] at hf
  rw [det_mul, det_one] at hq
  have hfn : F.det ≠ 0 := by intro hf0; simp [hf0] at hf
  have han : A.det ≠ 0 := by intro ha0; simp [ha0] at hf
  have hqn : Q.det ≠ 0 := by intro hq0; simp [hq0] at hq
  have hz : Z.det = J.det * (F.det * Q.det) := by
    simp only [Z, det_mul, normalize, det_fromBlocks_zero₁₂, det_one, mul_one]
  have hz' : Z.det ≠ 0 := hz ▸ mul_ne_zero hj (mul_ne_zero hfn hqn)
  have he := gram_log_le hm e hz'
  rw [hz, Real.log_mul hj (mul_ne_zero hfn hqn), Real.log_mul hfn hqn] at he
  have hf' := congrArg Real.log hf
  rw [Real.log_one, Real.log_mul (mul_ne_zero hfn han) hfn, Real.log_mul hfn han] at hf'
  have hq' := congrArg Real.log hq
  rw [Real.log_one, Real.log_mul hH.det_pos.ne' hqn] at hq'
  have hl : Real.log H.det + Fintype.card L * Real.log c ≤ Real.log M.det := by
    have hu := Real.log_le_log (mul_pos hH.det_pos (pow_pos hc _)) (compression hH h hc)
    rwa [Real.log_mul hH.det_pos.ne' (pow_ne_zero _ hc.ne'), Real.log_pow] at hu
  change Real.log |J.det| - Real.log A.det / 2 ≤
      -Real.log M.det - Fintype.card L * Real.log c +
        ((Zᴴ * four M e * Z).trace - Fintype.card (V ⊕ G ⊕ R)) / 2
  rw [Real.log_abs]
  linarith only [hf', hq', hl, he]

end Cancellation

end Mettapedia.Analysis.CovariantDeterminant
