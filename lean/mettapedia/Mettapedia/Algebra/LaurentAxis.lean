import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel

/-!
# Difference division along a split lattice direction

Write a Laurent polynomial as its finitely supported array of coefficients.
A split direction consists of a translation vector and an integer coordinate
which increases by one under that translation. Evaluation of the corresponding
variable at one projects the exponents onto the coordinate hyperplane.
Division after subtracting this evaluation is a finite sum along each line.

The coordinate need not be a standard one. In particular one can shift
several exponents at once while reading the coordinate of just one of them.
This is useful for translation-invariant tensors with a dependent momentum.
-/

noncomputable section
set_option autoImplicit false
open Finset

namespace Mettapedia.Algebra.Laurent

variable {P : Type*}

/-- Laurent coefficients in the exponent group. -/
abbrev Poly (P : Type*) := P →₀ ℝ

/-- A unit monomial at exponent x. -/
def mono (x : P) : Poly P := Finsupp.single x 1

/-- Extend a specification on unit monomials by linearity. -/
def extend (f : P → Poly P) : Module.End ℝ (Poly P) :=
  Finsupp.linearCombination ℝ f

@[simp] theorem extend_mono (f : P → Poly P) (x : P) : extend f (mono x) = f x := by
  simp [extend, mono]

theorem ext_mono {E : Type*} [AddCommGroup E] [Module ℝ E] {f g : Poly P →ₗ[ℝ] E}
    (h : ∀ x, f (mono x) = g (mono x)) : f = g := by
  refine Finsupp.lhom_ext fun x r => ?_
  have e : Finsupp.single x r = r • mono x := by simp [mono, Finsupp.smul_single]
  rw [e, map_smul, map_smul, h]

/-- Evaluation with all Laurent variables set to one. -/
def aug : Poly P →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ fun _ => 1

variable [AddCommGroup P]

/-- A first derivative at the identity, in logarithmic coordinates. -/
def moment (p : P →+ ℤ) : Poly P →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ fun x => (p x : ℝ)

omit [AddCommGroup P] in
@[simp] theorem aug_mono (x : P) : aug (mono x) = 1 := by simp [aug, mono]

@[simp] theorem moment_mono (p : P →+ ℤ) (x : P) : moment p (mono x) = p x := by
  simp [moment, mono]

/-- Multiplication by the monomial of exponent v minus one. -/
def diff (v : P) : Module.End ℝ (Poly P) := extend fun x => mono (x + v) - mono x

@[simp] theorem diff_mono (v x : P) :
    diff v (mono x) = mono (x + v) - mono x := extend_mono _ _

@[simp] theorem aug_diff (v : P) (f : Poly P) : aug (diff v f) = 0 := by
  have he : aug.comp (diff v) = 0 := by apply ext_mono; intro x; simp
  exact LinearMap.congr_fun he f

theorem moment_diff (p : P →+ ℤ) (v : P) (f : Poly P) :
    moment p (diff v f) = (p v : ℝ) * aug f := by
  have he : (moment p).comp (diff v) = (p v : ℝ) • (aug (P := P)) := by
    apply ext_mono
    intro x
    simp
  exact LinearMap.congr_fun he f

theorem diff_comm (u v : P) : Commute (diff u) (diff v) := by
  apply ext_mono
  intro x
  simp only [Module.End.mul_apply, diff_mono, map_sub, add_right_comm x u v]
  abel

/-- An exponent increment with a choice of coordinate on its lines. -/
structure Axis (P : Type*) [AddCommGroup P] where
  step : P
  pos : P →+ ℤ
  unit : pos step = 1

namespace Axis

/-- The representative of the line with coordinate zero. -/
def origin (a : Axis P) (x : P) : P := x - a.pos x • a.step

@[simp] theorem origin_pos (a : Axis P) (x : P) : a.pos (a.origin x) = 0 := by
  simp [origin, map_zsmul, a.unit]

theorem origin_add (a : Axis P) (x v : P) :
    a.origin (x + v) = a.origin x + a.origin v := by
  simp only [origin, map_add, add_zsmul]
  abel

@[simp] theorem origin_step (a : Axis P) (x : P) :
    a.origin (x + a.step) = a.origin x := by
  rw [origin_add]
  simp [origin, a.unit]

/-- Evaluation at one in a single Laurent coordinate. -/
def eval (a : Axis P) : Module.End ℝ (Poly P) := extend fun x => mono (a.origin x)

@[simp] theorem eval_mono (a : Axis P) (x : P) :
    a.eval (mono x) = mono (a.origin x) := extend_mono _ _

theorem eval_diff (a : Axis P) (v : P) :
    a.eval * diff v = diff (a.origin v) * a.eval := by
  apply ext_mono
  intro x
  simp [Module.End.mul_apply, origin_add]

@[simp] theorem eval_diff_self (a : Axis P) : a.eval * diff a.step = 0 := by
  apply ext_mono
  intro x
  simp [Module.End.mul_apply]

theorem eval_comm (a : Axis P) {v : P} (h : a.pos v = 0) : Commute a.eval (diff v) := by
  have he : a.origin v = v := by simp [origin, h]
  show _ * _ = _ * _
  rw [eval_diff, he]

section Interval
variable {E : Type*} [AddCommGroup E]

/-- Sum along the oriented integer interval from zero to n. -/
def along (f : ℤ → E) (n : ℤ) := (∑ i ∈ Ico 0 n, f i) - ∑ i ∈ Ico n 0, f i

@[simp] theorem along_zero (f : ℤ → E) : along f 0 = 0 := by simp [along]

theorem along_step (f : ℤ → E) (n : ℤ) :
    along f (n+1) = along f n + f n := by
  unfold along
  by_cases hn : 0 ≤ n
  · have hs : insert n (Ico 0 n) = Ico 0 (n+1) := by
      ext k
      simp only [mem_insert, mem_Ico]
      omega
    rw [← hs, sum_insert (by simp)]
    rw [Ico_eq_empty_of_le (show 0 ≤ n+1 by omega), Ico_eq_empty_of_le hn]
    simp [add_comm]
  · have hs : insert n (Ico (n+1) 0) = Ico n 0 := by
      ext k
      simp only [mem_insert, mem_Ico]
      omega
    rw [Ico_eq_empty_of_le (show n+1 ≤ 0 by omega), Ico_eq_empty_of_le (show n ≤ 0 by omega),
      ← hs, sum_insert (by simp)]
    abel

theorem along_diff (f : ℤ → E) (n : ℤ) :
    along (fun i => f (i+1) - f i) n = f n - f 0 := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [along_step, ih]
    abel
  | pred n ih =>
    have h := along_step (fun i => f (i+1) - f i) (-(n : ℤ) - 1)
    rw [sub_add_cancel, ih] at h
    rw [← sub_eq_iff_eq_add] at h
    rw [← h]
    abel

end Interval

/-- The quotient by the difference after removing the evaluation at one. -/
def divide (a : Axis P) : Module.End ℝ (Poly P) :=
  extend fun x => along (fun n => mono (a.origin x + n • a.step)) (a.pos x)

@[simp] theorem divide_mono (a : Axis P) (x : P) :
    a.divide (mono x) = along (fun n => mono (a.origin x + n • a.step)) (a.pos x) :=
  extend_mono _ _

@[simp] theorem divide_diff (a : Axis P) : a.divide * diff a.step = 1 := by
  apply ext_mono
  intro x
  simp only [Module.End.mul_apply, Module.End.one_apply, diff_mono, map_sub, divide_mono,
    origin_step, map_add, a.unit, along_step]
  simp [origin]

theorem diff_divide (a : Axis P) : diff a.step * a.divide = 1 - a.eval := by
  apply ext_mono
  intro x
  simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply,
    divide_mono, eval_mono, along, map_sub, map_sum, diff_mono]
  have h := along_diff (fun n => mono (a.origin x + n • a.step)) (a.pos x)
  simp only [add_zsmul, one_zsmul, ← add_assoc, zero_smul, add_zero] at h
  simpa only [along, origin, sub_add_cancel] using h

theorem divide_comm (a : Axis P) {v : P} (h : a.pos v = 0) :
    Commute a.divide (diff v) := by
  apply ext_mono
  intro x
  have he : a.origin v = v := by simp [origin, h]
  simp only [Module.End.mul_apply, diff_mono, map_sub, divide_mono, map_add, h, add_zero,
    origin_add, he, along, map_sum, sum_sub_distrib]
  simp only [add_right_comm (a.origin x) v]
  abel

@[simp] theorem aug_eval (a : Axis P) (f : Poly P) : aug (a.eval f) = aug f := by
  have he : aug.comp a.eval = aug := by apply ext_mono; intro x; simp
  exact LinearMap.congr_fun he f

theorem moment_eval (a : Axis P) (p : P →+ ℤ) (f : Poly P) :
    moment p (a.eval f) = moment p f - (p a.step : ℝ) * moment a.pos f := by
  have he : (moment p).comp a.eval = moment p - (p a.step : ℝ) • moment a.pos := by
    apply ext_mono
    intro x
    simp [origin, map_zsmul, mul_comm]
  exact LinearMap.congr_fun he f

/-- The constant coefficient in the Taylor expansion of a divided
difference only sees the first derivative of the original polynomial. -/
@[simp] theorem aug_divide (a : Axis P) (f : Poly P) :
    aug (a.divide f) = moment a.pos f := by
  have h := congrArg (moment a.pos) (LinearMap.congr_fun a.diff_divide f)
  simpa only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub,
    moment_diff, moment_eval, a.unit, Int.cast_one, one_mul, sub_self, sub_zero] using h

end Axis
end Mettapedia.Algebra.Laurent
