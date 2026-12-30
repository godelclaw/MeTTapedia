import Mettapedia.Analysis.WeightedMatrixPowers

/-!
# Ordered insertions between signed powers

In a power of a perturbed matrix, sum each uninterrupted run of the
original matrix before taking entrywise bounds. A spatial row estimate
for the runs then pays for all ordered insertions, including the terms
with consecutive insertions. The initial row constant is charged only
once per run.
-/

set_option autoImplicit false
noncomputable section

open Finset Matrix Real

namespace Mettapedia.Analysis.PowerInsertions

section Words

variable {R : Type*} [Semiring R]

/-- Split at the first insertion and allow an empty initial run. -/
def series (U : ℕ → R) (D : R) : ℕ → R
  | 0 => U 0
  | n+1 => U (n+1) + ∑ j ∈ range (n+1), U j * D * series U D (n-j)
termination_by n => n
decreasing_by omega

theorem ordered (A D : R) (n : ℕ) :
    (A+D)^(n+1) = A^(n+1) +
        ∑ j ∈ range (n+1), A^j * D * (A+D)^(n-j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (A+D), add_mul, sum_range_succ', pow_succ' A]
    conv_lhs => lhs; rhs; rw [ih]
    simp only [mul_add, Finset.mul_sum, pow_succ' A, Nat.succ_sub_succ_eq_sub,
      tsub_zero, pow_zero, one_mul, mul_assoc, add_assoc]

/-- No commutation of a perturbation with the original matrix is needed. -/
theorem powers (A D : R) (n : ℕ) :
    series (fun j => A^j) D n = (A+D)^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [series]
    | succ n =>
      rw [series, ordered A D n]
      exact congrArg (_ + ·) (sum_congr rfl fun j _ =>
        by rw [ih (n-j) (by omega)])

end Words

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Mat (ι : Type*) := Matrix ι ι ℝ

/-- Control by an entrywise envelope and a multiplicative transport cost. -/
def Dominated (w : ι → ι → ℝ) (A U : Mat ι) : Prop :=
  ∀ i j, w i j * |A i j| ≤ U i j

variable {w : ι → ι → ℝ} {A B U V : Mat ι}

omit [Fintype ι] [DecidableEq ι] in
lemma Dominated.nonneg (h : Dominated w A U) (hw : ∀ i j, 0 ≤ w i j) (i j : ι) :
    0 ≤ U i j := (mul_nonneg (hw i j) (abs_nonneg _)).trans (h i j)

omit [Fintype ι] [DecidableEq ι] in
lemma Dominated.add (h : Dominated w A U) (g : Dominated w B V)
    (hw : ∀ i j, 0 ≤ w i j) : Dominated w (A+B) (U+V) := by
  intro i j
  rw [Matrix.add_apply, Matrix.add_apply]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (hw i j)).trans ?_
  rw [mul_add]
  exact add_le_add (h i j) (g i j)

omit [DecidableEq ι] in
lemma Dominated.mul (h : Dominated w A U) (g : Dominated w B V)
    (hw : ∀ i j, 0 ≤ w i j) (ht : ∀ i j k, w i k ≤ w i j * w j k) :
    Dominated w (A * B) (U * V) := by
  intro i k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (hw i k)).trans ?_
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro j _
  rw [abs_mul]
  calc
    _ ≤ (w i j * w j k) * (|A i j| * |B j k|) :=
      mul_le_mul_of_nonneg_right (ht _ _ _) (by positivity)
    _ = (w i j * |A i j|) * (w j k * |B j k|) := by ring
    _ ≤ _ := mul_le_mul (h i j) (g j k)
      (mul_nonneg (hw _ _) (abs_nonneg _)) (h.nonneg hw _ _)

omit [Fintype ι] [DecidableEq ι] in
lemma Dominated.sum {J : Type*} {S : Finset J} {X Y : J → Mat ι}
    (hw : ∀ i j, 0 ≤ w i j) (h : ∀ j ∈ S, Dominated w (X j) (Y j)) :
    Dominated w (∑ j ∈ S, X j) (∑ j ∈ S, Y j) := by
  intro i k
  rw [Matrix.sum_apply, Matrix.sum_apply]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (hw i k)).trans ?_
  rw [Finset.mul_sum]
  exact sum_le_sum fun j hj => h j hj i k

theorem dominate {R : ℕ → Mat ι}
    (hw : ∀ i j, 0 ≤ w i j) (ht : ∀ i j k, w i k ≤ w i j * w j k)
    (hA : ∀ n, Dominated w (A^n) (R n)) (hB : Dominated w B V)
    (n : ℕ) : Dominated w ((A+B)^n) (series R V n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa [series] using hA 0
    | succ n =>
      rw [series, ordered A B n]
      refine (hA _).add (Dominated.sum hw fun j _ => ?_) hw
      exact ((hA j).mul hB hw ht).mul (ih _ (by omega)) hw ht

/-- Row budgets for the absolute expansion. -/
structure Budget (U : Mat ι) (d : ℝ) : Prop where
  pos : ∀ i j, 0 ≤ U i j
  cost : ∀ i, ∑ j, U i j ≤ d

variable {a b d : ℝ}

omit [DecidableEq ι] in
lemma Budget.add (h : Budget U a) (g : Budget V b) :
    Budget (U+V) (a+b) := by
  refine ⟨fun i j => add_nonneg (h.pos i j) (g.pos i j), fun i => ?_⟩
  simp only [Matrix.add_apply, Finset.sum_add_distrib]
  exact add_le_add (h.cost _) (g.cost _)

omit [DecidableEq ι] in
lemma Budget.mul (h : Budget U a) (g : Budget V b) (hb : 0 ≤ b) :
    Budget (U*V) (a*b) := by
  constructor
  · intro i j
    rw [Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (h.pos i k) (g.pos k j)
  intro i
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  refine le_trans (b := ∑ k, U i k * b) (sum_le_sum fun k _ => ?_) ?_
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (g.cost k) (h.pos i k)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (h.cost i) hb

omit [DecidableEq ι] in
lemma Budget.sum {J : Type*} {S : Finset J} {X : J → Mat ι} {c : J → ℝ}
    (h : ∀ j ∈ S, Budget (X j) (c j)) :
    Budget (∑ j ∈ S, X j) (∑ j ∈ S, c j) := by
  constructor
  · intro i k
    rw [Matrix.sum_apply]
    exact sum_nonneg fun j hj => (h j hj).pos _ _
  intro i
  simp only [Matrix.sum_apply]
  rw [sum_comm]
  exact sum_le_sum fun j hj => (h j hj).cost _

lemma rate_identity (a b d : ℝ) (n : ℕ) :
    b * a^(n+1) + (∑ j ∈ range (n+1), b * a^j * d *
        (b * (a + b*d)^(n-j))) = b * (a + b*d)^(n+1) := by
  have he := geom_sum₂_mul (a + b*d) a (n+1)
  rw [geom_sum₂_comm] at he
  simp only [Nat.add_sub_cancel, add_sub_cancel_left, Finset.sum_mul] at he
  calc
    _ = b * a^(n+1) + b * ∑ j ∈ range (n+1), a^j * (a+b*d)^(n-j) * (b*d) := by
      rw [Finset.mul_sum]
      exact congrArg (_ + ·) (sum_congr rfl fun j _ => by ring)
    _ = _ := by rw [he]; ring

/-- The perturbed rate is a + b*d when the signed runs have cost
b*a^n and the total perturbation row costs at most d. -/
theorem budget {R : ℕ → Mat ι} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hR : ∀ n : ℕ, Budget (R n) (b * a^n)) (hV : Budget V d)
    (n : ℕ) : Budget (series R V n) (b * (a+b*d)^n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa [series] using hR 0
    | succ n =>
      rw [series, ← rate_identity]
      refine (hR _).add (Budget.sum fun j _ => ?_)
      exact ((hR j).mul hV hd).mul (ih _ (by omega)) (by positivity)

open LocalizedLogDet

/-- Common entrywise budget based on the spatial decay of the signed powers. -/
def run (D : ι → ι → ℝ) (z a : ℝ) (n : ℕ) : Mat ι :=
  Matrix.of fun i j => exp (-(z/2) * D i j) * a^n

omit [DecidableEq ι] in
lemma run_budget {D : ι → ι → ℝ} {z : ℝ}
    (hs : ∀ i, ∑ j, exp (-(z/2) * D i j) ≤ b)
    (ha : 0 ≤ a) (n : ℕ) :
    Budget (run D z a n) (b * a^n) := by
  constructor
  · intro i j
    simp only [run, Matrix.of_apply]
    positivity
  intro i
  simp only [run, Matrix.of_apply, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hs i) (by positivity)

/-- The same sum controls all perturbations with the stated individual
entry budgets. The transport weight is retained on every jump, including
jumps between insertions in a closed word. -/
theorem spatial {r z C : ℝ}
    (ha : Bound A r) (hp : A.PosSemidef) (hr : 0 < r)
    (D : ι → ι → ℝ) (hd : ∀ i j, 0 ≤ D i j) (hs : ∀ i j, D i j = D j i)
    (h₀ : ∀ i, D i i = 0) (ht : ∀ i j k, |D i k - D j k| ≤ D i j)
    (hz : 0 < z) (hc : 0 < C)
    (hrow : ∀ i, ∑ j, |A i j| * ((1+D i j)^2 * exp (z*D i j)) ≤ C)
    (hb : 0 ≤ b) (hsum : ∀ i, ∑ j, exp (-(z/2) * D i j) ≤ b)
    (hd' : 0 ≤ d) (hV : Budget V d)
    (hB : Dominated (fun i j => exp (z/2 * D i j)) B V) (n : ℕ) :
    let t := r + z^2 * (C + C^2 / r)
    Dominated (fun i j => exp (z/2 * D i j)) ((A+B)^n) (series (run D z t) V n) ∧
    Budget (series (run D z t) V n) (b * (t + b*d)^n) := by
  let t := r + z^2 * (C + C^2 / r)
  have ht' : 0 ≤ t := by unfold t; positivity
  refine ⟨dominate (fun _ _ => (exp_pos _).le) ?_ ?_ hB n,
    budget ht' hb hd' (run_budget hsum ht') hV n⟩
  · intro i j k
    rw [← exp_add, exp_le_exp, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      (sub_le_iff_le_add.mp (le_trans (le_abs_self _) (ht i j k))) (by positivity)
  intro k i j
  have he := WeightedMatrixPowers.spatial ha hp hr D hd hs h₀ ht hz hc hrow k i j
  rw [run, Matrix.of_apply, ← mul_le_mul_iff_right₀ (exp_pos (z/2 * D i j)),
    ← mul_assoc, ← exp_add, ← mul_assoc (exp _) (exp _), ← exp_add,
    show z/2 * D i j + z/2 * D i j = z * D i j by ring,
    show z/2 * D i j + -(z/2) * D i j = 0 by ring, exp_zero, one_mul]
  exact he

end Mettapedia.Analysis.PowerInsertions
