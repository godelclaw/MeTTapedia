import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mettapedia.Combinatorics.WitnessRigidity.ReadProductSlice

/-!
# Eliminating a single coordinate in a family of finite observables
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ReadProduct
open Finset Real
open scoped Classical BigOperators

noncomputable section

variable {I J X Z : Type*} {S : Finset J} {w : J → ℝ}

variable {B : I → Type*} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
variable {U V : Finset I} {D : J → Finset I} {f : J → (∀ i, B i) → ℝ}

def Depends (U : Finset I) (f : (∀ i, B i) → ℝ) :=
  ∀ x z, (∀ i ∈ U, x i = z i) → f x = f z

def average (i : I) (g : (∀ i, B i) → ℝ) (x : ∀ i, B i) :=
  free (fun u => g (Function.update x i u))

omit [∀ i, Nonempty (B i)] in
theorem erase_site {i : I} {g : (∀ i, B i) → ℝ}
    (h : Depends (insert i U ∩ V) g) : Depends (U ∩ V) (average i g) := by
  intro x z hh
  apply congrArg free
  funext u
  apply h
  intro j hj
  obtain ⟨hl,hr⟩ := mem_inter.mp hj
  by_cases hn : j = i
  · subst j;simp
  simpa only [Function.update_of_ne hn] using hh j (mem_inter.mpr
    ⟨(mem_insert.mp hl).resolve_left hn,hr⟩)

omit [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] in
theorem constant_site {i : I} {g : (∀ i, B i) → ℝ}
    (h : Depends (U ∩ V) g) (hi : i ∉ V) (x : ∀ i, B i) (u v : B i) :
    g (Function.update x i u) = g (Function.update x i v) := by
  apply h
  intro j hj
  have hn : j ≠ i := fun e => hi (e ▸ (mem_inter.mp hj).2)
  rw [Function.update_of_ne hn,Function.update_of_ne hn]

variable [Fintype I]

theorem refresh (g : (∀ i, B i) → ℝ) (i : I) :
    (𝔼 x, 𝔼 u, g (Function.update x i u)) = 𝔼 x, g x := by
  rw [expect_comm]
  exact Concentration.Interpolation.refresh g i

theorem free_average (g : (∀ i, B i) → ℝ) (i : I) : free (average i g) = free g := by
  apply Real.exp_injective
  rw [exp_free,exp_free]
  simp_rw [average,exp_free]
  exact refresh (fun x => exp (g x)) i

variable [Fintype J]

def touches (D : J → Finset I) (i : I) := univ.filter (fun j => i ∈ D j)

theorem eliminate (hw : ∀ j, 0 ≤ w j) (i : I)
    (hs : ∑ j ∈ touches D i, w j ≤ 1) (hf : ∀ j, Depends (U ∩ D j) (f j)) :
    (𝔼 x, exp (∑ j, w j * f j x)) ≤ 𝔼 x, exp (∑ j, w j * average i (f j) x) := by
  rw [← refresh (fun x => exp (∑ j, w j * f j x)) i]
  refine expect_le_expect (fun x _ => ?_)
  apply slice hw hs (fun j u => f j (Function.update x i u))
  intro j hj
  exact constant_site (hf j) (fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)) x

end

end Mettapedia.Combinatorics.WitnessRigidity.ReadProduct
