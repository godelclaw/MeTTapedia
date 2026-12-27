import Mettapedia.Combinatorics.WitnessRigidity.PhaseChoiceEven
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Tactic.FieldSimp

/-!
# The group of Laurent monomials with fourth-root phases
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianTerm
open AddMonoidAlgebra Complex PhaseChoice
open scoped Classical

abbrev P := AddMonoidAlgebra ℂ ℤ

@[ext] structure Term where
  deg : ℤ
  phase : ℂ
  quartic : phase ^ 4 = 1

namespace Term

theorem nz (s : Term) : s.phase ≠ 0 := fourth_nonzero s.quartic

noncomputable instance : CommGroup Term where
  one := ⟨0,1,one_pow _⟩
  mul a b := ⟨a.deg + b.deg,a.phase*b.phase,by simp [mul_pow,a.quartic,b.quartic]⟩
  inv a := ⟨-a.deg,a.phase⁻¹,by simp [inv_pow,a.quartic]⟩
  mul_assoc a b c := Term.ext (add_assoc _ _ _) (mul_assoc _ _ _)
  one_mul a := Term.ext (zero_add _) (one_mul _)
  mul_one a := Term.ext (add_zero _) (mul_one _)
  mul_comm a b := Term.ext (add_comm _ _) (mul_comm _ _)
  inv_mul_cancel a := Term.ext (neg_add_cancel _) (inv_mul_cancel₀ a.nz)

noncomputable instance : Neg Term :=
  ⟨fun a => ⟨a.deg,-a.phase,by rw [Even.neg_pow (by decide : Even 4),a.quartic]⟩⟩

noncomputable def pol (s : Term) : P := single s.deg s.phase

@[simp] theorem deg_one : (1 : Term).deg = 0 := rfl
@[simp] theorem phase_one : (1 : Term).phase = 1 := rfl
@[simp] theorem deg_mul (s t : Term) : (s*t).deg = s.deg + t.deg := rfl
@[simp] theorem phase_mul (s t : Term) : (s*t).phase = s.phase * t.phase := rfl
@[simp] theorem deg_neg (s : Term) : (-s).deg = s.deg := rfl
@[simp] theorem phase_neg (s : Term) : (-s).phase = -s.phase := rfl
@[simp] theorem deg_inv (s : Term) : (s⁻¹).deg = -s.deg := rfl
@[simp] theorem phase_inv (s : Term) : (s⁻¹).phase = s.phase⁻¹ := rfl

@[simp] theorem pol_one : pol 1 = 1 := rfl
@[simp] theorem pol_mul (s t : Term) : (s*t).pol = s.pol * t.pol := by
  simp [pol,single_mul_single]
@[simp] theorem pol_neg (s : Term) : (-s).pol = -s.pol := by simp [pol]
@[simp] theorem pol_ne (s : Term) : s.pol ≠ 0 := single_ne_zero.mpr s.nz
@[simp] theorem inverse (s : Term) : s.pol * (s⁻¹).pol = 1 := by rw [← pol_mul]; simp

theorem injective : Function.Injective pol := by
  intro s t e
  have v := congrArg (fun p : P => p.coeff s.deg) e
  by_cases h : s.deg = t.deg
  · exact Term.ext h (by simpa [pol,h] using v)
  simp [pol,Ne.symm h,s.nz] at v

theorem translate (p : P) (s : Term) (d : ℤ) :
    (p*s.pol).coeff d = p.coeff (d-s.deg) * s.phase := by
  simp [pol,coeff_mul_single_apply,sub_eq_add_neg]

end Term

end Mettapedia.Combinatorics.WitnessRigidity.GaussianTerm
