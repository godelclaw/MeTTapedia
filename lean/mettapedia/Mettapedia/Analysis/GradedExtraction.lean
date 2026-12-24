import Mettapedia.Analysis.ResponseExtraction
import Mathlib.Data.Nat.Choose.Sum

/-!
# Extracting responses by total degree

Each transition splits into finitely many channels of integer degree.
A weighted estimate for their sum on different inputs yields simultaneous
error bounds for all total degree cutoffs. The error constant is independent
of both the number of channels and the number of transitions. The last
channel may collect an entire infinite dimensional subspace.
-/

set_option autoImplicit false
noncomputable section

open Finset

namespace Mettapedia.Analysis.GradedExtraction

/-- Geometric average on the cutoff index, including the boundary value. -/
def average (w : ℝ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | k+1 => w * average w f k + (1-w) * f (k+1)

variable {w : ℝ} {ι : Type*} [Fintype ι]

theorem average_mono (hw : 0 ≤ w) (hu : w ≤ 1) {f g : ℕ → ℝ}
    (h : ∀ i, f i ≤ g i) (k : ℕ) : average w f k ≤ average w g k := by
  induction k with
  | zero => exact h _
  | succ k ih =>
    rw [average, average]
    exact add_le_add (mul_le_mul_of_nonneg_left ih hw)
      (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr hu))

theorem average_sum (w : ℝ) (f : ι → ℕ → ℝ) (k : ℕ) :
    average w (fun j ↦ ∑ i, f i j) k = ∑ i, average w (f i) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [average, ih, mul_sum, mul_sum, ← sum_add_distrib]
    rfl

theorem average_lower (hw : 0 ≤ w) (hu : w ≤ 1) {f : ℕ → ℝ}
    (hf : ∀ i, 0 ≤ f i) (k : ℕ) :
    w^k * f 0 ≤ average w f k := by
  induction k with
  | zero => simp [average]
  | succ k ih =>
    rw [average, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hw).trans
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hu) (hf _)))

/-- Spending one degree shifts the cutoff by one and costs a factor w.
At cutoff zero the same boundary error is used again. -/
theorem delay_one (hu : w ≤ 1) {f : ℕ → ℝ}
    (hf : ∀ i, 0 ≤ f i) (k : ℕ) :
    average w (fun j ↦ w * f (j-1)) k ≤ average w f k := by
  have he (n : ℕ) : average w (fun j ↦ w * f (j-1)) (n+1) =
      w * average w f n := by
    induction n with
    | zero => simp [average]; ring
    | succ n ih =>
      rw [average, ih, average]
      simp only [Nat.succ_sub_one]
      ring
  cases k with
  | zero => exact mul_le_of_le_one_left (hf _) hu
  | succ k =>
    rw [he, average]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hu) (hf _))

theorem delay (hw : 0 ≤ w) (hu : w ≤ 1) {f : ℕ → ℝ}
    (hf : ∀ i, 0 ≤ f i) (l k : ℕ) :
    average w (fun j ↦ w^l * f (j-l)) k ≤ average w f k := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hn (i : ℕ) : 0 ≤ w^l * f (i-l) := mul_nonneg (pow_nonneg hw _) (hf _)
    have h := (delay_one hu hn k).trans ih
    simpa only [pow_succ', mul_assoc, Nat.sub_sub, Nat.add_comm 1 l] using h

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Channel degrees need neither be distinct nor consecutive. -/
structure Step (I X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  degree : I → ℕ
  part : I → X →ₗ[ℝ] Y
  mass : I → X → ℝ

def Step.Valid (S : Step ι X Y) (w : ℝ) : Prop :=
  (∀ i x, 0 ≤ S.mass i x) ∧ (∀ x, ∑ i, S.mass i x = ‖x‖^2) ∧
  ∀ x : ι → X, ‖∑ i, S.part i (x i)‖^2 ≤
    ∑ i, w^(S.degree i) * S.mass i (x i)

/-- The weighted estimate at a single step transfers to the geometric
average of errors across all cutoffs. -/
theorem Step.pass {S : Step ι X Y} (h : S.Valid w) (hw : 0 ≤ w) (hu : w ≤ 1)
    (e : ℕ → X) (k : ℕ) :
    average w (fun j ↦ ‖∑ i, S.part i (e (j - S.degree i))‖^2) k ≤
      average w (fun j ↦ ‖e j‖^2) k := by
  refine (average_mono hw hu (fun j ↦ h.2.2 (fun i ↦ e (j - S.degree i))) k).trans ?_
  rw [average_sum]
  have hs : (fun j ↦ ‖e j‖^2) = fun j ↦ ∑ i, S.mass i (e j) :=
    funext fun j ↦ (h.2.1 (e j)).symm
  rw [hs, average_sum]
  exact sum_le_sum fun i _ ↦ delay hw hu (fun j ↦ h.1 i (e j)) _ _

variable {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (T : ∀ i, Step ι (E i) (E (i+1)))

def evolve (x : E 0) : (i : ℕ) → E i
  | 0 => x
  | i+1 => ∑ j, (T i).part j (evolve x i)

/-- Sum of ordered histories of total degree strictly less than k. -/
def keep (x : E 0) : (i k : ℕ) → E i
  | _, 0 => 0
  | 0, _+1 => x
  | i+1, k+1 => ∑ j, (T i).part j (keep x i (k+1 - (T i).degree j))

def error (x : E 0) (i k : ℕ) := evolve T x i - keep T x i k

@[simp] theorem error_zero (x : E 0) (i : ℕ) : error T x i 0 = evolve T x i := by
  simp [error, keep]

theorem error_step (x : E 0) (i k : ℕ) :
    error T x (i+1) k = ∑ j, (T i).part j (error T x i (k - (T i).degree j)) := by
  cases k with
  | zero => simp [evolve]
  | succ k => simp only [error, keep, evolve, map_sub, sum_sub_distrib]

variable {n : ℕ}

/-- The single estimate includes the full norm at cutoff zero. -/
theorem simultaneous (x : E 0) (k : ℕ) (hw : 0 ≤ w) (hu : w ≤ 1)
    (h : ∀ i < n, (T i).Valid w) :
    average w (fun j ↦ ‖error T x n j‖^2) k ≤ w^k * ‖x‖^2 := by
  induction n with
  | zero =>
    apply le_of_eq
    induction k with
    | zero => simp [average, evolve]
    | succ k ih =>
      rw [average, ih]
      simp [error, evolve, keep, pow_succ', mul_assoc]
  | succ n ih =>
    simp_rw [error_step]
    exact (Step.pass (h n (Nat.lt_succ_self _)) hw hu (error T x n) k).trans
      (ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi))

/-- The factor on the squared loss has no dependence on depth. -/
theorem truncate (x : E 0) {k : ℕ} (hk : 0 < k) (hw : 0 ≤ w) (hu : w < 1)
    (h : ∀ i < n, (T i).Valid w) :
    ‖evolve T x n - keep T x n k‖^2 ≤
      w^k / (1-w) * (‖x‖^2 - ‖evolve T x n‖^2) := by
  cases k with
  | zero => exact (lt_irrefl _ hk).elim
  | succ k =>
    have hb := simultaneous T x (k+1) hw hu.le h
    have hc := average_lower hw hu.le (fun j ↦ sq_nonneg ‖error T x n j‖) k
    rw [error_zero] at hc
    rw [average] at hb
    rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hu), pow_succ' w]
    rw [pow_succ' w] at hb
    change ‖error T x n (k+1)‖^2 * _ ≤ _
    linarith only [hb, mul_le_mul_of_nonneg_left hc hw]

section Construction

variable {Z H : Type*} [NormedAddCommGroup Z] [NormedAddCommGroup H]
    [InnerProductSpace ℝ Z] [InnerProductSpace ℝ H]

open scoped RealInnerProductSpace

/-- Projections in a common larger space followed by a single operator. -/
def project (d : ι → ℕ) (P : ι → X →ₗ[ℝ] Z) (A : Z →ₗ[ℝ] H) : Step ι X H :=
  ⟨d, fun i ↦ A.comp (P i), fun i x ↦ ‖P i x‖^2⟩

private theorem young (z h : Z) {u : ℝ} (hu : 0 < u) :
    2 * ⟪z, h⟫ ≤ u * ‖z‖^2 + ‖h‖^2 / u := by
  rw [add_comm (u * ‖z‖^2), ← sub_le_iff_le_add, le_div_iff₀ hu]
  linarith only [sq_nonneg (u * ‖z‖ - ‖h‖),
    mul_le_mul_of_nonneg_right ((le_abs_self ⟪z, h⟫).trans
      (abs_real_inner_le_norm z h)) hu.le]

/-- A joint weighted estimate for the reverse images of the components
is enough, including when some degrees occur more than once. -/
theorem of_reverse (hw : 0 < w) (d : ι → ℕ) (P : ι → X →ₗ[ℝ] Z)
    (A : Z →ₗ[ℝ] H) (R : ι → H → Z)
    (hs : ∀ x, ∑ i, ‖P i x‖^2 = ‖x‖^2)
    (ha : ∀ i x h, ⟪A (P i x), h⟫ = ⟪P i x, R i h⟫)
    (he : ∀ h, ∑ i, ‖R i h‖^2 / w^(d i) ≤ ‖h‖^2) :
    (project d P A).Valid w := by
  refine ⟨fun _ _ ↦ sq_nonneg _, hs, ?_⟩
  intro x
  let z := ∑ i, A (P i (x i))
  have hb : 2 * ‖z‖^2 ≤
      ∑ i, (w^(d i) * ‖P i (x i)‖^2 + ‖R i z‖^2 / w^(d i)) := by
    rw [← real_inner_self_eq_norm_sq]
    change 2 * ⟪∑ i, A (P i (x i)), z⟫ ≤ _
    rw [sum_inner, mul_sum]
    exact sum_le_sum fun i _ ↦ by rw [ha]; exact young _ _ (pow_pos hw _)
  rw [sum_add_distrib] at hb
  change ‖z‖^2 ≤ ∑ i, w^(d i) * ‖P i (x i)‖^2
  linarith only [hb, he z]

end Construction


/-- Factorial moments divided by the derivative factorial become binomial
coefficients. The joint estimate then gives a geometric price per degree. -/
theorem binomial (a : ℝ) (ha : 0 < a) {m : ℕ} (d : ι → ℕ)
    (hd : ∀ i, d i ≤ m) (g : ι → ℝ) :
    ∑ i, g i / (a / (1 + a))^(d i) =
      ∑ j ∈ range (m+1), (a⁻¹)^j * ∑ i, ((d i).choose j : ℝ) * g i := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  have hi : (a / (1 + a))⁻¹ = a⁻¹ + 1 := by field_simp
  rw [div_eq_mul_inv, ← inv_pow, hi, add_pow, mul_sum]
  have hs : range (d i+1) ⊆ range (m+1) := range_mono (Nat.succ_le_succ (hd i))
  refine (sum_subset hs (fun j _ hj ↦ ?_)).trans ?_
  · have hj' : d i < j := Nat.le_of_not_gt (fun h ↦ hj (mem_range.mpr h))
    simp [Nat.choose_eq_zero_of_lt hj']
  · exact sum_congr rfl fun j _ ↦ by rw [one_pow]; ring

end Mettapedia.Analysis.GradedExtraction
