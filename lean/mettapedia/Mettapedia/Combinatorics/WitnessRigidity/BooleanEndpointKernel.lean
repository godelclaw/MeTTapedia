import Mettapedia.Combinatorics.WitnessRigidity.SharpPairsPairs

/-!
# Checking full spark by ruling out kernel vectors with a zero coordinate
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BooleanEndpoint
open Finset Matrix PrimitiveRows WideMinors GenericCompletion LaminarMinors AssignmentTrace TightWeights DisjointCosets SharpPairs
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable [Field K] {m n : ℕ}

theorem spark {A : Table r (Fin (r+1)) K}
    (test : ∀ v, A *ᵥ v = 0 → ∀ i, v i = 0 → v = 0) : IndependentColumns A := by
  intro c hc
  rw [minors,nonsingular]
  intro w zero
  let v := Function.extend c w (0 : Fin (r+1) → K)
  have vc : v ∘ c = w := funext (hc.extend_apply w _)
  have outside (i) (hi : i ∉ Set.range c) : v i = 0 := Function.extend_apply' _ _ _ hi
  obtain ⟨i,hi⟩ : ∃ i, i ∉ Set.range c := by
    by_contra! h
    have le := Fintype.card_le_of_surjective c h
    simp at le
  have eq : A *ᵥ v = 0 := by
    funext l
    have e : ((A.submatrix id c) *ᵥ w) l = (A *ᵥ v) l := by
      refine Fintype.sum_of_injective c hc _ _ (fun j hj => ?_) (fun j => ?_)
      · rw [outside j hj,mul_zero]
      rw [← vc]
      rfl
    exact e.symm.trans (congrFun zero l)
  rw [← vc,test v eq i (outside i hi)]
  rfl

theorem height_one (K : Type*) [Field K] (n : ℕ) : Cube K 1 n := by
  let B : Table 1 (Fin n) K := Matrix.of fun _ _ => 1
  refine ⟨B,⟨0,rfl⟩,fun _ _ => .inr rfl,fun c _ => ?_⟩
  simp [minors,B]

theorem height_two (K : Type*) [Field K] : ¬Cube K 2 3 := by
  intro c
  have := c.bound (by decide)
  omega

end Mettapedia.Combinatorics.WitnessRigidity.BooleanEndpoint
