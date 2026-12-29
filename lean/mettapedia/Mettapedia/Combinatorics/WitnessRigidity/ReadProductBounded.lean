import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mettapedia.Combinatorics.WitnessRigidity.ReadProductDyadic

/-!
# Bounded differences for uniform finite product spaces
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ReadProduct
open Finset Real
open scoped Classical BigOperators

noncomputable section

variable {I X Z : Type*} {B : I → Type*} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
variable {U : Finset I} {f : (∀ i, B i) → ℝ} {c : I → ℝ} {i : I}

def Bounded (f : (∀ i, B i) → ℝ) (c : I → ℝ) :=
  ∀ i x y, (∀ j, j ≠ i → x j = y j) → f x - f y ≤ c i

theorem compare [Fintype X] [Nonempty X] {u v : X → ℝ} {a : ℝ} (h : ∀ x, u x - v x ≤ a) :
    free u - free v ≤ a := by
  rw [sub_le_iff_le_add,← exp_le_exp,exp_add,exp_free,exp_free,mul_expect]
  apply expect_le_expect
  intro x _
  rw [← exp_add]
  exact exp_le_exp.mpr (sub_le_iff_le_add.mp (h x))

theorem Bounded.average (h : Bounded f c) (i : I) :
    Bounded (ReadProduct.average i f) c := by
  intro j x y he
  apply compare
  intro u
  apply h
  intro z hz
  by_cases hh : z = i
  · subst z;simp
  rw [Function.update_of_ne hh,Function.update_of_ne hh,he z hz]

omit [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] in
theorem Bounded.slice (h : Bounded f c) (x : ∀ i, B i) (i : I) :
    Spread (fun z => f (Function.update x i z)) (c i) := by
  intro u v
  apply h
  intro j hj
  rw [Function.update_of_ne hj,Function.update_of_ne hj]

variable [Fintype I]

theorem Bounded.step (h : Bounded f c) (i : I) :
    (𝔼 x, ReadProduct.average i f x) ≤ (𝔼 x, f x) + (c i)^2 / 8 := by
  have he := expect_le_expect (s := univ) (fun x _ => (h.slice x i).hoeffding)
  rw [expect_add_distrib,refresh,Fintype.expect_const] at he
  exact he

theorem Bounded.on (h : Bounded f c) (hu : Depends U f) :
    free f ≤ (𝔼 x, f x) + ∑ i ∈ U, (c i)^2/8 := by
  induction U using Finset.induction_on generalizing f with
  | empty =>
    obtain ⟨x⟩ := (inferInstance : Nonempty (∀ i, B i))
    have he : f = (fun _ => f x) := funext (fun z => hu z x (by simp))
    rw [he,free_const,Fintype.expect_const,sum_empty,add_zero]
  | @insert i U hi ih =>
    have hh : Depends (U ∩ univ) (ReadProduct.average i f) :=
      erase_site (by simpa using hu)
    rw [inter_univ] at hh
    have hl := ih (h.average i) hh
    rw [free_average] at hl
    rw [sum_insert hi]
    linarith only [hl,h.step i]

theorem Bounded.mcdiarmid (h : Bounded f c) :
    free f ≤ (𝔼 x, f x) + ∑ i, (c i)^2/8 := by
  apply h.on
  exact fun x y he => congrArg f (funext fun i => he i (mem_univ _))

end

end Mettapedia.Combinatorics.WitnessRigidity.ReadProduct
