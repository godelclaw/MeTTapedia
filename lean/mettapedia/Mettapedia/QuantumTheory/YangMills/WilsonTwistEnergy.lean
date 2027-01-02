import Mettapedia.QuantumTheory.YangMills.SU2WilsonCoordinates
import Mathlib.Algebra.Order.Chebyshev

/-!
# An action obstruction for four-dimensional Wilson twists

Take the four ordered periods at a common vertex. The plane signs
prescribe how each period should commute with all the others. If the
four sign columns and the all-positive column are distinct, the unit
quaternions cannot realize all these relations to small error.

A rectangular filling controls that error using the *corrected*
plaquette chords. Averaging over the common vertex avoids a loss of
two powers of the side of the torus.
-/

noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
open scoped Quaternion RealInnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonTwistEnergy

open StrongCouplingCrossing
abbrev Axis := Fin 4

/-- The extra index denotes the constant quaternion 1. -/
abbrev Index := Option Axis

private theorem gram (v : Index → ℍ) (hv : ∀ i, ‖v i‖ = 1)
    (h : ∀ i j, i ≠ j → |⟪v i, v j⟫| < 1/4) : False := by
  have hi : LinearIndependent ℝ v := by
    refine Fintype.linearIndependent_iff.mpr fun c he j => ?_
    by_contra hj
    obtain ⟨i, _, hm⟩ := exists_max_image univ (fun i => |c i|) univ_nonempty
    have hc : 0 < |c i| := (abs_pos.mpr hj).trans_le (hm j (mem_univ _))
    let S := univ.erase i
    have hs : S.card = 4 := by simp [S, Index, Axis]
    let f := fun k => c k * ⟪v i, v k⟫
    have hf : ∑ k ∈ S, f k = -c i := by
      have hh := congrArg (fun q => ⟪v i, q⟫) he
      simp only [inner_sum, real_inner_smul_right, inner_zero_right] at hh
      have hsum : (∑ k ∈ S, f k) + f i = 0 :=
        (sum_erase_add univ f (mem_univ i)).trans hh
      rw [show f i = c i by simp [f, hv]] at hsum
      exact eq_neg_of_add_eq_zero_left hsum
    have hb : ∑ k ∈ S, |f k| < ∑ _k ∈ S, |c i| * (1/4) := by
      apply sum_lt_sum_of_nonempty (card_pos.mp (by omega))
      intro k hk
      unfold f
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hm k (mem_univ _)) (abs_nonneg _))
        (mul_lt_mul_of_pos_left (h i k (mem_erase.mp hk).1.symm) hc)
    have hlt := (abs_sum_le_sum_abs f S).trans_lt hb
    rw [hf, abs_neg, sum_const, hs, nsmul_eq_mul] at hlt
    norm_num at hlt
    linarith
  have hcard := hi.fintype_card_le_finrank
  rw [Quaternion.finrank_eq_four] at hcard
  simp [Index, Axis] at hcard

private theorem left_isometry (a x y : ℍ) (ha : ‖a‖ = 1) :
    ⟪a * x,a * y⟫ = ⟪x,y⟫ := by
  have h := norm_sub_sq_real (a*x) (a*y)
  rw [← mul_sub, norm_mul, norm_mul, norm_mul, ha] at h
  linarith only [h, norm_sub_sq_real x y]

private theorem right_isometry (a x y : ℍ) (ha : ‖a‖ = 1) :
    ⟪x * a,y * a⟫ = ⟪x,y⟫ := by
  have h := norm_sub_sq_real (x*a) (y*a)
  rw [← sub_mul, norm_mul, norm_mul, norm_mul, ha] at h
  linarith only [h, norm_sub_sq_real x y]

private theorem separated (a x y : ℍ) (s t : ℝ)
    (ha : ‖a‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hs : |s| = 1) (hst : s*t = -1)
    (h₁ : ‖a*x - s • (x*a)‖ < 1/4) (h₂ : ‖a*y - t • (y*a)‖ < 1/4) :
    |⟪x,y⟫| < 1/4 := by
  have p := abs_real_inner_le_norm (a*x - s • (x*a)) (a*y)
  have q := abs_real_inner_le_norm (s • (x*a)) (a*y - t • (y*a))
  rw [norm_mul, ha, hy, one_mul, mul_one, inner_sub_left, left_isometry a _ _ ha] at p
  rw [norm_smul, Real.norm_eq_abs, hs, norm_mul, ha, hx, one_mul, one_mul, one_mul, inner_sub_right,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_left, right_isometry a _ _ ha,
    ← mul_assoc t s, mul_comm t s, hst] at q
  rw [real_inner_smul_left] at p
  have p₁ := abs_lt.mp (p.trans_lt h₁)
  have q₁ := abs_lt.mp (q.trans_lt h₂)
  rw [abs_lt]
  constructor <;> linarith

/-- Different commutation signs separate the approximate eigenvectors
under translations on the left and right by a single quaternion. -/
theorem incompatible (a : Axis → ℍ) (ha : ∀ i, ‖a i‖ = 1)
    (s : Axis → Index → ℝ) (hs : ∀ i j, |s i j| = 1)
    (h0 : ∀ i, s i none = 1)
    (hd : ∀ j k, j ≠ k → ∃ i, s i j * s i k = -1) :
    ∃ i j : Axis, 1/4 ≤ ‖a i * a j - s i (some j) • (a j * a i)‖ := by
  by_contra! h
  let v : Index → ℍ := fun j => j.elim 1 a
  have hv : ∀ j, ‖v j‖ = 1 := by
    rintro (_|j)
    · exact norm_one
    · exact ha j
  have ht (i j) : ‖a i * v j - s i j • (v j * a i)‖ < 1/4 := by
    cases j with
    | none => simp [v, h0]
    | some j => exact h i j
  refine gram v hv fun j k hjk => ?_
  obtain ⟨i,hi⟩ := hd j k hjk
  exact separated _ _ _ _ _ (ha i) (hv j) (hv k) (hs i j) hi (ht i j) (ht i k)

section Grid
variable {X : Type*} [AddCommGroup X]

/-- Ordered product on a line, always starting at x. -/
def line (u : X → ℍ) (e : X) (x : X) : ℕ → ℍ
  | 0 => 1
  | k+1 => u x * line u e (x+e) k

lemma norm_line {u : X → ℍ} (hu : ∀ x, ‖u x‖ = 1) (e x : X) (m : ℕ) :
    ‖line u e x m‖ = 1 := by
  induction m generalizing x with
  | zero => simp [line]
  | succ m ih => rw [line, norm_mul, hu, ih, one_mul]

private lemma sign_prod {s : X → ℝ} (hs : ∀ x, |s x| = 1) (e x : X) (n : ℕ) :
    |∏ i ∈ range n, s (x+i • e)| = 1 := by
  rw [abs_prod]
  simp [hs]

private lemma reverse (x y : ℍ) {s : ℝ} (hs : |s| = 1) :
    ‖x - s • y‖ = ‖y - s • x‖ := by
  rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp hs with rfl|rfl
  · simp only [one_smul, norm_sub_rev x y]
  · simp only [neg_smul, one_smul, sub_neg_eq_add, add_comm x y]

private lemma strip {u : X → ℍ} (hu : ∀ x, ‖u x‖ = 1) (a : X → ℍ)
    (e v x : X) {s : X → ℝ} (hs : ∀ x, |s x| = 1) (m : ℕ) :
    ‖a x * line u e (x+v) m -
      (∏ i ∈ range m, s (x+i • e)) • (line u e x m * a (x+m • e))‖ ≤
    ∑ i ∈ range m, let y := x+i • e
      ‖a y * u (y+v) - s y • (u y * a (y+e))‖ := by
  induction m generalizing x with
  | zero => simp [line]
  | succ m ih =>
    rw [line, line, prod_range_succ', sum_range_succ']
    simp only [zero_smul, add_zero, succ_nsmul, ← add_assoc,
      add_right_comm x v e, add_right_comm x _ e]
    let t := ∏ i ∈ range m, s (x+e+i • e)
    let L := line u e (x+e+v) m
    let B := line u e (x+e) m * a (x+e+m • e)
    have h₁ := norm_mul (a x * u (x+v) - s x • (u x * a (x+e))) L
    rw [show ‖L‖ = 1 from norm_line hu _ _ _, mul_one] at h₁
    have h₂ : ‖s x • (u x * (a (x+e) * L - t • B))‖ ≤
        ∑ i ∈ range m, let y := x+e+i • e
          ‖a y * u (y+v) - s y • (u y * a (y+e))‖ := by
      rw [norm_smul, Real.norm_eq_abs, hs, norm_mul, hu, one_mul, one_mul]
      exact ih (x+e)
    refine le_trans ?_ (add_le_add h₂ h₁.le)
    refine le_trans ?_ (norm_add_le _ _)
    apply le_of_eq
    congr 1
    dsimp only [L, B, t]
    simp only [mul_sub, sub_mul, smul_sub, smul_mul_assoc, mul_smul_comm,
      mul_assoc, mul_smul, smul_comm (s x)]
    abel

/-- The gap between the two orders around a square, including the face sign. -/
def chord (u w : X → ℍ) (e f : X) (s : X → ℝ) (x : X) : ℝ :=
  ‖u x * w (x+e) - s x • (w x * u (x+f))‖

/-- Fill a rectangle in two steps. The factors in each line retain their order. -/
theorem rectangle {u w : X → ℍ} (hu : ∀ x, ‖u x‖ = 1) (hw : ∀ x, ‖w x‖ = 1)
    (e f x : X) {s : X → ℝ} (hs : ∀ x, |s x| = 1) (m n : ℕ) :
    ‖line u e x m * line w f (x+m • e) n -
        (∏ j ∈ range n, ∏ i ∈ range m, s (x+j • f+i • e)) •
          (line w f x n * line u e (x+n • f) m)‖ ≤
      ∑ j ∈ range n, ∑ i ∈ range m, chord u w e f s (x+j • f+i • e) := by
  refine (strip hw (fun y => line u e y m) f (m • e) x
    (fun y => sign_prod hs e y m) n).trans ?_
  apply sum_le_sum
  intro j _
  let y := x + j • f
  rw [reverse _ _ (sign_prod hs e y m)]
  refine (strip hu w e f y hs m).trans ?_
  apply sum_le_sum
  intro i _
  exact (reverse _ _ (hs _)).le

private lemma plane (g : X → ℝ) (e f x : X) (m n : ℕ) :
    (∑ j ∈ range n, ∑ i ∈ range m, g (x+j • f+i • e))^2 ≤
      (m:ℝ)*n * ∑ j ∈ range n, ∑ i ∈ range m, g (x+j • f+i • e)^2 := by
  have hh := sq_sum_le_card_mul_sum_sq (s := range n ×ˢ range m)
    (f := fun a => g (x+a.1 • f+a.2 • e))
  rw [card_product, card_range, card_range, Nat.cast_mul, mul_comm (n:ℝ), sum_product,
    sum_product] at hh
  exact hh

private lemma sum_plane [Fintype X] (g : X → ℝ) (e f : X) (m n : ℕ) :
    (∑ x : X, ∑ j ∈ range n, ∑ i ∈ range m, g (x+j • f+i • e)) =
      (m:ℝ)*n * ∑ x, g x := by
  rw [sum_comm]
  have h (i j : ℕ) : (∑ x : X, g (x+j • f+i • e)) = ∑ x : X, g x := by
    simp_rw [add_assoc]
    exact Equiv.sum_comp (Equiv.addRight _) g
  simp_rw [sum_comm (s := (univ : Finset X)) (t := range m), h]
  simp only [sum_const, card_range, nsmul_eq_mul]
  ring

/-- A symmetric choice of central signs. The column at none is implicit. -/
structure Twist where
  sign : Axis → Axis → ℝ
  unit : ∀ i j, |sign i j| = 1
  symm : ∀ i j, sign i j = sign j i
  diag : ∀ i, sign i i = 1

/-- The four sign columns are distinct from each other and the trivial one. -/
def Twist.Separates (ω : Twist) : Prop :=
  ∀ j k : Index, j ≠ k → ∃ i, j.elim 1 (ω.sign i) * k.elim 1 (ω.sign i) = -1

/-- A signed curvature cost on each oriented pair. -/
def square (u : Axis → X → ℍ) (e : Axis → X) (s : Axis → Axis → X → ℝ)
    (i j : Axis) (x : X) := chord (u i) (u j) (e i) (e j) (s i j) x ^ 2

private theorem ordered (a : Axis → ℍ) (ha : ∀ i, ‖a i‖ = 1) {ω : Twist} (ho : ω.Separates) :
    ∃ i j : Axis, i < j ∧ 1/4 ≤ ‖a i * a j - ω.sign i j • (a j * a i)‖ := by
  obtain ⟨i,j,h⟩ := incompatible a ha (fun i k => k.elim 1 (ω.sign i))
    (fun i k => by cases k <;> simp [ω.unit]) (fun _ => rfl) ho
  change 1/4 ≤ ‖a i * a j - ω.sign i j • (a j * a i)‖ at h
  rcases lt_trichotomy i j with hi|hi|hi
  · exact ⟨i,j,hi,h⟩
  · subst j
    norm_num [ω.diag] at h
  · rw [reverse _ _ (ω.unit i j), ω.symm i j] at h
    exact ⟨j,i,hi,h⟩

/-- Each plane is counted once. The periods may be different, and the
placement of the face signs within each full plane is arbitrary. -/
theorem grid_bound [Fintype X] {u : Axis → X → ℍ} (hu : ∀ i x, ‖u i x‖ = 1)
    (e : Axis → X) (m : Axis → ℕ) (he : ∀ i, m i • e i = 0)
    {s : Axis → Axis → X → ℝ} (hs : ∀ i j x, |s i j x| = 1)
    {ω : Twist} (ho : ω.Separates)
    (ht : ∀ i j x, (∏ b ∈ range (m j), ∏ a ∈ range (m i),
       s i j (x+b • e j+a • e i)) = ω.sign i j) :
    (Fintype.card X : ℝ) / 16 ≤
      ∑ p : Plane 4, ((m p.val.1 : ℝ)*m p.val.2)^2 *
        ∑ x, square u e s p.val.1 p.val.2 x := by
  let A (i j : Axis) (x : X) :=
    (m i : ℝ)*m j * ∑ b ∈ range (m j), ∑ a ∈ range (m i),
      square u e s i j (x+b • e j+a • e i)
  have ha (i j x) : 0 ≤ A i j x := by
    unfold A square
    positivity
  have hx (x : X) : 1/16 ≤ ∑ p : Plane 4, A p.val.1 p.val.2 x := by
    obtain ⟨i,j,hij,h⟩ := ordered (fun i => line (u i) (e i) x (m i))
      (fun i => norm_line (hu i) _ _ _) ho
    have hr := rectangle (hu i) (hu j) (e i) (e j) x (hs i j) (m i) (m j)
    rw [ht, he, he, add_zero] at hr
    have hd : 1/16 ≤ A i j x := by
      refine le_trans ?_ (plane (chord (u i) (u j) (e i) (e j) (s i j))
        (e i) (e j) x (m i) (m j))
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (h.trans hr) 2)
    have hb := single_le_sum (f := fun p : Plane 4 => A p.val.1 p.val.2 x)
      (fun p _ => ha p.val.1 p.val.2 x) (mem_univ (⟨(i,j),hij⟩ : Plane 4))
    exact hd.trans hb
  have hb := sum_le_sum (s := univ) (fun x _ => hx x)
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one, sum_comm] at hb
  refine hb.trans_eq ?_
  apply sum_congr rfl
  intro p _
  unfold A
  rw [← mul_sum, sum_plane, sq, ← mul_assoc]

end Grid

open SU2WilsonBlockPilot SU2WilsonCoordinates

/-- Extents are specified as in the Wilson tori, with three added to each. -/
abbrev Sites (l : Axis → ℕ) := (i : Axis) → ZMod (l i + 3)

def shift (l : Axis → ℕ) (i : Axis) : Sites l :=
  fun k => if k = i then 1 else 0

def Twist.stack (ω : Twist) {l : Axis → ℕ} (i j : Axis) (x : Sites l) : ℝ :=
  if x i = 0 ∧ x j = 0 then ω.sign i j else 1

variable {l : Axis → ℕ}

lemma Twist.abs_stack (ω : Twist) (i j : Axis) (x : Sites l) :
    |ω.stack i j x| = 1 := by
  unfold stack
  split
  · exact ω.unit i j
  · exact abs_one

private theorem wraps (l : Axis → ℕ) (i : Axis) : (l i + 3) • shift l i = 0 := by
  ext k
  by_cases hk : k = i
  · subst k
    simp [Pi.smul_apply, shift, nsmul_eq_mul]
  · simp [Pi.smul_apply, shift, hk]

private theorem single {m : ℕ} [NeZero m] (x : ZMod m) (t : ℝ) :
    (∏ i ∈ range m, if x + (i : ZMod m) = 0 then t else 1) = t := by
  have he (i : ℕ) (hi : i ∈ range m) : x + (i : ZMod m) = 0 ↔ i = (-x).val := by
    constructor
    · intro h
      rw [add_eq_zero_iff_neg_eq] at h
      rw [h, ZMod.val_natCast_of_lt (mem_range.mp hi)]
    · intro h
      rw [h, ZMod.natCast_zmod_val, add_neg_cancel]
  refine Eq.trans ?_ ((prod_ite_eq' (range m) (-x).val (fun _ => t)).trans
    (ite_eq_left (mem_range.mpr (ZMod.val_lt (-x)))))
  exact prod_congr rfl fun i hi => by simp only [he i hi]

theorem Twist.plane (ω : Twist) (i j : Axis) (x : Sites l) :
    (∏ b ∈ range (l j + 3), ∏ a ∈ range (l i + 3),
       ω.stack i j (x+b • shift l j+a • shift l i)) = ω.sign i j := by
  by_cases h : i = j
  · subst j
    simp [stack, ω.diag]
  have hi (b : ℕ) :
      (∏ a ∈ range (l i + 3), ω.stack i j (x+b • shift l j+a • shift l i)) =
        if x j + b = 0 then ω.sign i j else 1 := by
    simp only [stack, Pi.add_apply, Pi.smul_apply]
    have hji : j ≠ i := Ne.symm h
    simp only [shift, h, hji, ite_false, ite_true, smul_zero, nsmul_one, add_zero]
    split
    next ht => simp only [ht, and_true]; exact single (x i) _
    next ht => simp [ht]
  simp_rw [hi]
  exact single _ _

/-- Wilson action density with the sign at the actual plaquette. -/
def faceAction (ω : Twist) (U : Sites l × Axis → SU2) (x : Sites l) (i j : Axis) : ℝ :=
  1 - ω.stack i j x *
    (quaternion (U (x,i) * U (x+shift l i,j) * (U (x+shift l j,i))⁻¹ * (U (x,j))⁻¹)).re

theorem square_eq (ω : Twist) (U : Sites l × Axis → SU2) (x : Sites l) (i j : Axis) :
    square (fun i y => quaternion (U (y,i))) (shift l) ω.stack i j x =
      2 * faceAction ω U x i j := by
  let a := U (x,i) * U (x+shift l i,j)
  let b := U (x,j) * U (x+shift l j,i)
  let s := ω.stack i j x
  have h : (quaternion a - s • quaternion b) * quaternion b⁻¹ =
      quaternion (a * b⁻¹) - s • (1 : ℍ) := by
    rw [sub_mul, smul_mul_assoc, ← quaternion_mul, ← quaternion_mul, mul_inv_cancel, quaternion_one]
  have hn := congrArg (fun q : ℍ => ‖q‖^2) h
  rw [norm_mul, norm_quaternion, mul_one, norm_sub_sq_real _ (s • (1 : ℍ)),
    norm_quaternion, real_inner_smul_right, norm_smul, norm_one, Real.norm_eq_abs,
    show |s| = 1 from ω.abs_stack i j x, Quaternion.inner_def, star_one, mul_one] at hn
  unfold square chord faceAction
  simp only [a, b, mul_inv_rev, ← mul_assoc, quaternion_mul] at hn
  simp only [quaternion_mul]
  unfold s at hn
  linarith only [hn]

/-- For rectangular periods each Wilson term carries the square of the
area of its coordinate two-torus. -/
theorem rectangular_action {ω : Twist} (ho : ω.Separates) (U : Sites l × Axis → SU2) :
    (∏ i, ((l i + 3 : ℕ) : ℝ)) / 32 ≤
      ∑ p : Plane 4, (((l p.val.1 + 3 : ℕ) : ℝ) * ((l p.val.2 + 3 : ℕ) : ℝ))^2 *
        ∑ x, faceAction ω U x p.val.1 p.val.2 := by
  have hh := grid_bound (u := fun i y => quaternion (U (y,i))) (fun _ _ => norm_quaternion _)
    (shift l) (fun i => l i + 3) (wraps l) ω.abs_stack ho ω.plane
  have hc : Fintype.card (Sites l) = ∏ i, (l i + 3) := by
    unfold Sites
    rw [Fintype.card_pi]
    simp only [ZMod.card]
  rw [hc, Nat.cast_prod] at hh
  simp_rw [square_eq, ← mul_sum, mul_left_comm _ (2:ℝ), ← mul_sum] at hh
  linarith only [hh]

/-- On the original cubic tori the signed Wilson action is bounded away
from zero, independently of the volume. The stack is at the two zero
coordinates of each selected plane. -/
theorem cube_action {ω : Twist} (ho : ω.Separates) {n : ℕ} (U : Link 4 n → SU2) :
    1/32 ≤ ∑ p : Plaquette 4 n, (1 - ω.stack (l := fun _ => n) p.2.val.1 p.2.val.2 p.1 *
      (quaternion (holonomy (fun k => U (linkAt p k)))).re) := by
  have hh := rectangular_action (l := fun _ => n) ho U
  simp only [prod_const, card_univ, Axis, Fintype.card_fin, ← mul_sum] at hh
  rw [Fintype.sum_prod_type, sum_comm]
  let r : ℝ := ((n + 3 : ℕ) : ℝ)
  have hr : 0 < r^4 := by unfold r; positivity
  apply le_of_mul_le_mul_left _ hr
  rw [show r^4 * (1/32) = r^4/32 by ring]
  rw [← show r^4 = (r*r)^2 by ring] at hh
  exact hh

/-- A nonsingular binary twist matrix gives the required separation. -/
theorem Twist.separates_of_injective {ω : Twist} (M : Axis → Axis → ZMod 2)
    (hM : Function.Injective fun v : Axis → ZMod 2 => fun i => ∑ j, M i j * v j)
    (hw : ∀ i j, ω.sign i j = if M i j = 0 then 1 else -1) :
    ω.Separates := by
  let e (j : Index) (k : Axis) : ZMod 2 := if j = some k then 1 else 0
  have he (j k : Index) (hh : e j = e k) : j = k := by
    cases j with
    | none =>
      cases k with
      | none => rfl
      | some b => simpa [e] using congrFun hh b
    | some a =>
      cases k with
      | none => simpa [e] using congrFun hh a
      | some b =>
        by_contra hn
        have hn' : b ≠ a := fun h => hn (congrArg some h.symm)
        simpa [e,hn'] using congrFun hh a
  let f (i : Axis) (j : Index) := ∑ r, M i r * e j r
  have hf (i j) : Option.elim j 1 (ω.sign i) = if f i j = 0 then 1 else -1 := by
    cases j with
    | none => simp [f,e]
    | some j => simp [f,e,hw, mul_ite]
  intro j k hne
  by_contra! h
  refine hne (he j k (hM ?_))
  funext i
  change f i j = f i k
  specialize h i
  rw [hf,hf] at h
  generalize f i j = a, f i k = b at *
  revert h
  have hcase : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hcase a with rfl|rfl <;> rcases hcase b with rfl|rfl <;> norm_num

/-- All six coordinate planes twisted. -/
def Twist.all : Twist where
  sign i j := if i = j then 1 else -1
  unit i j := by split <;> simp
  symm i j := by simp only [eq_comm (a := i) (b := j)]
  diag i := by simp

theorem Twist.all_separates : Twist.all.Separates := by
  rintro (_|i) (_|j) h
  · exact (h rfl).elim
  · obtain ⟨k,hk⟩ := exists_ne j
    exact ⟨k,by simp [Twist.all,hk]⟩
  · obtain ⟨k,hk⟩ := exists_ne i
    exact ⟨k,by simp [Twist.all,hk]⟩
  · have hij : i ≠ j := by simpa using h
    exact ⟨i,by simp [Twist.all,hij]⟩

end Mettapedia.QuantumTheory.YangMills.WilsonTwistEnergy
