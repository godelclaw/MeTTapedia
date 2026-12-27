import Mettapedia.Combinatorics.WitnessRigidity.BooleanEndpointBinary

/-!
# No room for two extra columns in characteristic two
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BooleanEndpoint
open Finset Matrix PrimitiveRows WideMinors GenericCompletion LaminarMinors AssignmentTrace TightWeights DisjointCosets SharpPairs
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable [Field K] {m n : ℕ}

theorem constant_of_two (two : (2 : K) = 0) {D : Table a (Fin n) K}
    (bits : ∀ i, ReachableRows.binary (D i)) (all : IndependentColumns D)
    (wide : a + 2 ≤ n) (i : Fin a) (x y : Fin n) : D i x = D i y := by
  by_cases eq : x = y
  · rw [eq]
  let s := ({x,y} : Finset (Fin n))ᶜ
  have room : Fintype.card (Fin a) ≤ Fintype.card s := by
    unfold s
    rw [Fintype.card_fin,Fintype.card_coe,card_compl,
      Fintype.card_fin,card_pair eq]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le room
  let c : Fin a → Fin n := fun j => e j
  have same (z) (outside : z ∉ s) : D i z + ∑ j, D i (c j) = 0 := by
    have hc : Function.Injective (Fin.cons z c) := by
      refine Fin.cons_injective_iff.mpr ⟨?_,fun _ _ h => e.injective (Subtype.ext h)⟩
      rintro ⟨j,rfl⟩
      exact outside (e j).property
    simpa [Fin.sum_univ_succ] using relation two bits all hc i
  exact add_right_cancel ((same x (by simp [s])).trans (same y (by simp [s])).symm)

theorem width_of_two (two : (2 : K) = 0) (h : Cube K a n) (ha : 2 ≤ a) : n ≤ a + 1 := by
  by_contra! wide
  obtain ⟨D,_,bits,all⟩ := h
  have inj := Fin.castLE_injective (show a ≤ n by omega)
  apply all _ inj
  exact det_zero_of_column_eq
    (show (⟨0,by omega⟩ : Fin a) ≠ ⟨1,by omega⟩ from fun h =>
      absurd (congrArg Fin.val h) (by exact Nat.zero_ne_one)) (fun k => constant_of_two two bits all wide k _ _)

end Mettapedia.Combinatorics.WitnessRigidity.BooleanEndpoint
