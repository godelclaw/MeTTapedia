import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mettapedia.Combinatorics.WitnessRigidity.ReadProductStep

/-!
# Finner's inequality for finite independent inputs in exponential coordinates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ReadProduct
open Finset Real
open scoped Classical BigOperators

noncomputable section

variable {I J X Z : Type*} {S : Finset J} {w : J → ℝ}

variable {B : I → Type*} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
variable {U V : Finset I} {D : J → Finset I} {f : J → (∀ i, B i) → ℝ}

variable [Fintype I] [Fintype J]

def Fractional (D : J → Finset I) (w : J → ℝ) :=
  (∀ j, 0 ≤ w j) ∧ ∀ i, ∑ j ∈ touches D i, w j ≤ 1

theorem Fractional.bound_on (h : Fractional D w)
    (hf : ∀ j, Depends (U ∩ D j) (f j)) :
    (𝔼 x, exp (∑ j, w j * f j x)) ≤ exp (∑ j, w j * free (f j)) := by
  induction U using Finset.induction_on generalizing f with
  | empty =>
    have he (j) (x) : f j x = free (f j) := by
      have hh : f j = (fun _ => f j x) :=
        funext (fun z => hf j z x (by simp))
      exact ((congrArg free hh).trans (free_const _)).symm
    have hu (x) : (∑ j, w j * f j x) = ∑ j, w j * free (f j) :=
      sum_congr rfl fun j _ => congrArg (w j * ·) (he j x)
    simp_rw [hu]
    exact (Fintype.expect_const _).le
  | @insert i U _ ih =>
    refine (eliminate h.1 i (h.2 i) hf).trans ?_
    have he := ih (f := fun j => average i (f j)) (fun j => erase_site (hf j))
    simpa only [free_average] using he

theorem Fractional.finner (h : Fractional D w) (hf : ∀ j, Depends (D j) (f j)) :
    free (fun x => ∑ j, w j * f j x) ≤ ∑ j, w j * free (f j) := by
  apply exp_le_exp.mp
  rw [exp_free]
  exact h.bound_on (U := univ) (by simpa)

theorem read_bound {r : ℕ} (hr : 0 < r)
    (hd : ∀ i, (touches D i).card ≤ r) (hf : ∀ j, Depends (D j) (f j)) :
    free (fun x => (∑ j, f j x) / r) ≤ (∑ j, free (f j)) / r := by
  have hh : Fractional D (fun _ => 1 / (r : ℝ)) := by
    refine ⟨fun _ => by positivity,fun i => ?_⟩
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hd i
  have he := hh.finner hf
  simpa only [one_div,inv_mul_eq_div,← sum_div] using he

end

end Mettapedia.Combinatorics.WitnessRigidity.ReadProduct
