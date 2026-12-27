import Mettapedia.Combinatorics.WitnessRigidity.SharpPairsAll

/-!
# The all-ones obstruction without a characteristic assumption
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SharpPairs
open Finset Matrix MvPolynomial PrimitiveRows WideMinors GenericCompletion LaminarMinors AssignmentTrace TightWeights
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

open ReachableRows MonomialChart DisjointCosets

variable [Field K] {V : Submodule K (J → K)} {j : Fin r → J} [Fintype σ] [Fintype J] {U : σ → Set (Fin r × J)}

theorem ones (lam : Laminar U) (rect : Rectangles U) (big : Large (board K U))
    (pos : 0 < WideMinors.count (board K U))
    (hit : Attains (board K U) j) : 1 ∈ constants (board K U) := by
  by_contra out
  have room : WideMinors.count (board K U) ≤ r := by
    obtain ⟨s,T,f,sat⟩ := big.close
    rw [sat.count big f]
    simpa using card_le_univ s
  have lt := AssignmentTrace.small lam big (pos.trans_le room) out
  obtain ⟨exactly,all⟩ := exact_at lam rect big hit
  have inj := distinct (live big hit)
  have zero : ∀ v ∈ constants (board K U), v = 0 := by
    intro v hv
    apply sees lam rect big rfl hit (Fin.castLE room) (Fin.castLE_injective _) v hv
    intro i
    let l := Fin.castLE room i
    have le : WideMinors.count (board K U) ≤ (univ.erase l).card := by
      rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
      omega
    obtain ⟨x,sub,card⟩ := exists_subset_card_eq le
    exact rigid lam rect big out inj exactly card (all x card)
      (show l ∉ x from fun h => notMem_erase _ _ (sub h)) v hv
  have bot : constants (board K U) = ⊥ :=
    le_bot_iff.mp (fun v hv => by simp [zero v hv])
  rw [WideMinors.count,bot] at pos
  simp at pos

theorem basis (lam : Laminar U) (rect : Rectangles U)
    (big : Large (board K U)) (pos : 0 < a) (dim : WideMinors.count (board K U) = a)
    (hit : Attains (board K U) j) :
    ∃ B : Table a J K, LinearIndependent K (fun i => B i) ∧ (∃ i, B i = 1) ∧
      (∀ i, binary (B i)) ∧ Submodule.span K (Set.range (fun i => B i)) = constants (board K U) := by
  have gen : constants (board K U) = Submodule.span K
      {v | v ∈ constants (board K U) ∧ binary v} := by
    rw [← lam.transfer K] at big ⊢
    rw [chart_constants (lam.forest.chart K)]
    exact KernelDerivative.generators rect ((chart_large (lam.forest.chart K)).mp big)
  have room : a ≤ r := by
    obtain ⟨s,T,f,sat⟩ := big.close
    rw [← dim,sat.count big f]
    simpa using card_le_univ s
  have : Nonempty J := ⟨j ⟨0,pos.trans_le room⟩⟩
  exact choose_basis _ dim (SharpPairs.ones lam rect big (dim.symm ▸ pos) hit) gen

end Mettapedia.Combinatorics.WitnessRigidity.SharpPairs
