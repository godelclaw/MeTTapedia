import Mettapedia.Combinatorics.WitnessRigidity.PureAdviceBasis

/-!
# A normal form for the supply of pure second-degree outputs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PureAdvice
open Finset Module Submodule PrefixRank CutGap ScalarAdvice
open scoped Classical

variable {K D I J U : Type*} [Field K] [CommRing D] [Algebra K D]
noncomputable section

def Normal (K : Type*) [Field K] [Algebra K D] (I : Type*) (f : U → D) :=
  ∃ (s : Set I) (v : s → D) (w : (sᶜ : Set I) → D),
    LinearIndependent K v ∧ ∀ u, f u ∈ Space K v w

theorem normalize [Nontrivial D] {g : I → base K D} {f : U → D}
    (h : Supplies K g (output K ∘ f)) : Normal K I f := by
  obtain ⟨s,T,li,le,killed⟩ := pivots g
  let v (i : s) := first (g i)
  let w (i : (sᶜ : Set I)) := residual T (g i)
  have terms (i : I) : residual T (g i) ∈ Space K v w := by
    by_cases e : i ∈ s
    · rw [killed i e]
      exact zero_mem _
    · exact subset_span ⟨Sum.inl ⟨i,e⟩,rfl⟩
  have pairs (i j : I) : residual T (g i * g j) ∈ Space K v w := by
    rw [product]
    exact add_mem (add_mem (smul_mem _ _ (terms j)) (smul_mem _ _ (terms i)))
      (multiply (le i) (le j))
  refine ⟨s,v,w,li,fun u => ?_⟩
  have t := closure unit (tester T) (residual_one T) terms pairs (h u)
  rwa [Function.comp_apply,residual_output] at t

open Polynomial

theorem output_add (x y : D) : output K (x+y) = output K x + output K y := by
  apply Subtype.ext
  change X ^ 2 * C (x+y) = X ^ 2 * C x + X ^ 2 * C y
  rw [map_add,mul_add]

theorem output_smul (a : K) (x : D) : output K (a • x) = a • output K x := by
  apply Subtype.ext
  change X ^ 2 * C (a • x) = a • (X ^ 2 * C x)
  rw [Algebra.smul_def,Algebra.smul_def,Polynomial.algebraMap_apply,map_mul]
  ring

theorem output_span {V : Subalgebra K (base K D)} {b : J → D} {x : D}
    (h : ∀ i, output K (b i) ∈ V) (m : x ∈ span K (Set.range b)) :
    output K x ∈ V := by
  induction m using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨i,rfl⟩ := ht
    exact h i
  | zero =>
    have e : output K (0 : D) = 0 := by
      apply Subtype.ext
      change X ^ 2 * C (0 : D) = 0
      simp
    rw [e]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [output_add]
    exact add_mem hx hy
  | smul a x _ hx =>
    rw [output_smul]
    exact V.smul_mem hx a

end

end Mettapedia.Combinatorics.WitnessRigidity.PureAdvice
