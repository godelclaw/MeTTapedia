import Mettapedia.Combinatorics.WitnessRigidity.AssignmentTraceGlobal

/-!
# A necessary condition on the prescribed row space
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AssignmentTrace
open Finset Matrix MvPolynomial PrimitiveRows WideMinors GenericCompletion
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

open BinaryRealization LaminarMinors MonomialChart ReachableRows

variable [Field K] [Fintype J] {V : Submodule K (J → K)}

def Eligible (V : Submodule K (J → K)) (r : ℕ) :=
  Module.finrank K V ≤ r ∧ V = Submodule.span K {v | v ∈ V ∧ binary v} ∧
    (V = ⊥ ∨ 1 ∈ V ∨ (Module.finrank K V < r ∧ Coordinate V))

theorem necessary [Fintype σ] {U : σ → Set (Fin r × J)} (lam : Laminar U)
    (rect : Rectangles U) (opt : Optimal V (board K U)) : Eligible V r := by
  obtain ⟨big,rfl,exactly⟩ := opt
  obtain ⟨s,T,f,sat⟩ := big.close
  have room : WideMinors.count (board K U) ≤ r := by
    rw [sat.count big f]
    simpa using card_le_univ s
  refine ⟨room,?_,?_⟩
  · rw [← lam.transfer K] at big ⊢
    rw [chart_constants (lam.forest.chart K)]
    exact KernelDerivative.generators rect ((chart_large (lam.forest.chart K)).mp big)
  by_cases pos : 0 < r
  · by_cases root : 1 ∈ constants (board K U)
    · exact .inr (.inl root)
    have lt := small lam big pos root
    refine .inr (.inr ⟨lt,global lam rect big root lt ?_⟩)
    obtain ⟨g,gp⟩ := exists_content (minors (board K U))
    intro j hj
    obtain ⟨p,hp⟩ := gp.1 j
    exact ⟨g,p,gp,hp,exactly j hj g p gp hp⟩
  left
  exact Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (room.trans (Nat.not_lt.mp pos)))

end Mettapedia.Combinatorics.WitnessRigidity.AssignmentTrace
