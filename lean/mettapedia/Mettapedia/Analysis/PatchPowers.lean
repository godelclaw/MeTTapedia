import Mettapedia.Analysis.WeightedMatrixPowers

/-!
# Matrix powers on a regular patch

A spatial estimate for the row of a matrix polynomial can use a
quadratic form bound just on the patch read by that row. Compress
to the patch before estimating powers. The same compression gives
positivity on the interior for polynomials with nonnegative
coefficients. Neither argument needs a positive completion on the
original domain.
-/

open Matrix Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Mettapedia.Analysis.PatchPowers

open LocalizedLogDet

variable {ι : Type*} {A : Matrix ι ι ℝ} {S : Set ι} {r : ℝ}

/-- Compression padded by zero on the exterior. -/
def cut (A : Matrix ι ι ℝ) (S : Set ι) : Matrix ι ι ℝ :=
  of fun i j => if i ∈ S ∧ j ∈ S then A i j else 0

def Supported (S : Set ι) (x : ι → ℝ) := ∀ i, i ∉ S → x i = 0

variable [Fintype ι]

/-- Hypotheses on entries and tests inside the patch alone. -/
structure Regular (A : Matrix ι ι ℝ) (S : Set ι) (r : ℝ) : Prop where
  symm : ∀ i ∈ S, ∀ j ∈ S, A i j = A j i
  form : ∀ v, Supported S v →
    0 ≤ v ⬝ᵥ A *ᵥ v ∧ v ⬝ᵥ A *ᵥ v ≤ r * (v ⬝ᵥ v)

omit [Fintype ι] in
lemma cut_symm (h : ∀ i ∈ S, ∀ j ∈ S, A i j = A j i) :
    (cut A S).IsHermitian := by
  ext i j
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · simp [cut,hi,hj,h i hi j hj]
  all_goals simp [cut,hi,hj]

lemma Regular.bounds (h : Regular A S r) (hr : 0 ≤ r) :
    Bound (cut A S) r ∧ (cut A S).PosSemidef := by
  have he (v : ι → ℝ) : 0 ≤ v ⬝ᵥ cut A S *ᵥ v ∧
      v ⬝ᵥ cut A S *ᵥ v ≤ r * (v ⬝ᵥ v) := by
    let u : ι → ℝ := fun i => if i ∈ S then v i else 0
    have hu : Supported S u := fun i hi => by simp [u,hi]
    have hq : v ⬝ᵥ cut A S *ᵥ v = u ⬝ᵥ A *ᵥ u := by
      simp only [dotProduct,mulVec,Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [u,cut,hi,hj]
    have hn : u ⬝ᵥ u ≤ v ⬝ᵥ v := by
      apply sum_le_sum
      intro i _
      by_cases hi : i ∈ S <;> simp [u,hi,mul_self_nonneg]
    rw [hq]
    exact ⟨(h.form u hu).1, (h.form u hu).2.trans (mul_le_mul_of_nonneg_left hn hr)⟩
  refine ⟨⟨cut_symm h.symm,fun v => ?_⟩,
    .of_dotProduct_mulVec_nonneg (cut_symm h.symm) fun v => ?_⟩
  · rw [abs_of_nonneg (he v).1]
    exact (he v).2
  simpa only [star_trivial] using (he v).1

variable [DecidableEq ι] {D : ι → ι → ℝ} {R : ℝ} {i : ι}

omit [Fintype ι] [DecidableEq ι] in
def Inside (D : ι → ι → ℝ) (S : Set ι) (R : ℝ) (n : ℕ) (i : ι) :=
  ∀ k, D i k ≤ (n : ℝ) * R → k ∈ S

/-- Finite propagation uses only the range of rows starting in S. -/
theorem row (h₀ : ∀ i, D i i = 0)
    (ht : ∀ i j k, |D i k - D j k| ≤ D i j) (hr : 0 ≤ R)
    (hf : ∀ i ∈ S, ∀ j, A i j ≠ 0 → D i j ≤ R)
    {n : ℕ} (hi : Inside D S R n i) (j : ι) :
    (A^n) i j = (cut A S ^ n) i j := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',Matrix.mul_apply,Matrix.mul_apply]
    have hm : i ∈ S := hi i (by rw [h₀]; positivity)
    apply sum_congr rfl
    intro k _
    by_cases h : A i k = 0
    · simp [cut,h]
    have hb : Inside D S R n k := by
      intro u hu
      apply hi
      push_cast
      linarith only [hu,(abs_le.mp (ht i k u)).2,hf i hm k h]
    have hk : k ∈ S := hb k (by rw [h₀]; positivity)
    rw [ih hb]
    simp [cut,hm,hk]

/-- The spatial power estimate on one row, uniformly in the exterior. -/
theorem Regular.spatial (h : Regular A S r) (hr : 0 < r)
    (hd : ∀ i j, 0 ≤ D i j) (hs : ∀ i j, D i j = D j i)
    (h₀ : ∀ i, D i i = 0) (ht : ∀ i j k, |D i k - D j k| ≤ D i j)
    (hR : 0 ≤ R) (hf : ∀ i ∈ S, ∀ j, A i j ≠ 0 → D i j ≤ R)
    {z C : ℝ} (hz : 0 < z) (hc : 0 < C)
    (hrow : ∀ i ∈ S, ∑ j, |A i j| * ((1+D i j)^2 * exp (z*D i j)) ≤ C)
    {n : ℕ} (hi : Inside D S R n i) (j : ι) :
    exp (z*D i j) * |(A^n) i j| ≤ (r + z^2 * (C + C^2 / r))^n := by
  obtain ⟨hb,hp⟩ := h.bounds hr.le
  rw [row h₀ ht hR hf hi]
  refine WeightedMatrixPowers.spatial hb hp hr D hd hs h₀ ht hz hc ?_ n i j
  intro k
  by_cases hk : k ∈ S
  · refine le_trans (sum_le_sum fun u _ => ?_) (hrow k hk)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    by_cases hu : u ∈ S <;> simp [cut,hk,hu]
  simpa [cut,hk] using hc.le

/-- A nonnegative polynomial in the step, applied to held coordinates.
A lower bound on the constant term gives a lower bound on every
compression to those coordinates. -/
theorem Regular.polynomial (h : Regular A S r) (hr : 0 ≤ r)
    (h₀ : ∀ i, D i i = 0) (ht : ∀ i j k, |D i k - D j k| ≤ D i j)
    (hR : 0 ≤ R) (hf : ∀ i ∈ S, ∀ j, A i j ≠ 0 → D i j ≤ R)
    {n : ℕ} (v : ι → ℝ) (hv : ∀ i, v i ≠ 0 → Inside D S R n i)
    (α : ℝ) {f : ℕ → ℝ} (hc : ∀ k ≤ n, 0 ≤ f k) :
    α * (v ⬝ᵥ v) ≤
      v ⬝ᵥ ((α • (1 : Matrix ι ι ℝ) + ∑ k ∈ range (n+1), f k • A^k) *ᵥ v) := by
  rw [add_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
  apply le_add_of_nonneg_right
  rw [sum_mulVec,dotProduct_sum]
  apply sum_nonneg
  intro k hk
  have hn := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul]
  refine mul_nonneg (hc k hn) ?_
  have eq : v ⬝ᵥ A^k *ᵥ v = v ⬝ᵥ (cut A S)^k *ᵥ v := by
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : v i = 0
    · simp [hi]
    have hki : Inside D S R k i := fun j hj =>
      hv i hi j (hj.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hR))
    simp only [mulVec, dotProduct, row h₀ ht hR hf hki]
  rw [eq]
  simpa only [star_trivial] using ((h.bounds hr).2.pow k).dotProduct_mulVec_nonneg v

end Mettapedia.Analysis.PatchPowers
