import Mettapedia.Combinatorics.WitnessRigidity.ReachableRowsWitness

/-!
# Prescribing all coordinates on a maximal presentation

Multiplying each retained coordinate by a scalar gives a new blind
vector after clearing one pivot denominator.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CrossExchange
open Finset Matrix MvPolynomial PrimitiveRows WideMinors ReachableRows TightWeights
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable [Field K] [Fintype J] {A B : Table r J (Poly σ K)}
  {s : Finset (Fin r)} {j : Fin r → J} {y : J → Poly σ K}

theorem solve (B : Table r J (Poly σ K)) (j : Fin r → J) (w : Fin r → Poly σ K) :
    ∃ z, ∀ i, B i ⬝ᵥ z = minors B j * w i := by
  let M := B.submatrix id j
  let x := M.adjugate *ᵥ w
  have eq : M *ᵥ x = M.det • w := by
    rw [show x = _ from rfl,mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec]
  refine ⟨scatter j x,fun i => ?_⟩
  rw [scatter_eval]
  exact congrFun eq i

theorem blind (big : Large A) (f : Frame A s B) (sat : Closed A s B)
    (zero : ∀ i ∈ s, B i ⬝ᵥ y = 0) : Blind A y := by
  obtain ⟨w,_,eq,span⟩ := sat.basis big f
  intro v mem
  rw [span] at mem
  induction mem using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    rw [← eq,zero _ i.property]
  | zero => simp [dotProduct]
  | add v u _ _ h g =>
    rw [show (C ∘ (v+u) : J → Poly σ K) = (C ∘ v) + (C ∘ u) by funext; simp,
      add_dotProduct,h,g,zero_add]
  | smul a v _ h =>
    rw [show (C ∘ (a • v) : J → Poly σ K) = (C a : Poly σ K) • (C ∘ v) by funext; simp,
      smul_dotProduct,h,smul_zero]

theorem lift (big : Large A) (f : Frame A s B) (sat : Closed A s B) (h : Blind A y)
    (j : Fin r → J) (u : Fin r → K) :
    ∃ z, Blind A z ∧ ∀ k, B k ⬝ᵥ z = minors B j * (C (u k) * (B k ⬝ᵥ y)) := by
  obtain ⟨z,eq⟩ := solve B j (fun k => C (u k) * (B k ⬝ᵥ y))
  refine ⟨z,blind big f sat (fun i hi => ?_),eq⟩
  rw [eq,h.fixed f hi,mul_zero,mul_zero]

end Mettapedia.Combinatorics.WitnessRigidity.CrossExchange
