import Mettapedia.GraphTheory.Kempe.Chain
import Mathlib.SetTheory.Cardinal.Finite

/-! # Counting components from a partition into saturated chains

Disjoint connected active lists, saturated under active neighbours and
covering every active vertex, enumerate the actual Kempe components.
The certificate concerns one field; it does not enumerate colourings.
-/

namespace SimpleGraph.Coloring

noncomputable section

variable {V α J : Type*} {G : SimpleGraph V} [Fintype J]
  (C : G.Coloring α) (a b : α)
  (chains : J → List V) (roots : J → V)
  (connected : ∀ j, (chains j).IsChain G.Adj)
  (active : ∀ j v, v ∈ chains j → C v = a ∨ C v = b)
  (saturated : ∀ j v, v ∈ chains j → ∀ w, G.Adj v w →
    (C w = a ∨ C w = b) → w ∈ chains j)
  (based : ∀ j, roots j ∈ chains j)
  (disjoint : ∀ i j v, v ∈ chains i → v ∈ chains j → i = j)
  (cover : ∀ v, (C v = a ∨ C v = b) → ∃ j, v ∈ chains j)

include connected active saturated based disjoint cover in
/-- This is the number of all actual components, including closed ones. -/
theorem componentCount_eq_of_chains :
    Nat.card (C.bicoloredSubgraph a b).ConnectedComponent = Fintype.card J := by
  let rootActive (j : J) : roots j ∈ C.bicoloredSet a b :=
    active j _ (based j)
  let component (j : J) : (C.bicoloredSubgraph a b).ConnectedComponent :=
    (C.bicoloredSubgraph a b).connectedComponentMk ⟨roots j,rootActive j⟩
  have members (j : J) (v : V) :
      v ∈ C.kempeComponentSet a b (component j) ↔ v ∈ chains j :=
    C.kempe_component_iff_mem_chain a b (component j) (chains j)
      (connected j) (active j) (saturated j) (based j)
      (C.mem_kempeComponentSet_self (rootActive j)) v
  have injective : Function.Injective component := by
    intro i j equal
    have onJ : roots j ∈ C.kempeComponentSet a b (component i) := by
      rw [equal]
      exact C.mem_kempeComponentSet_self (rootActive j)
    exact disjoint i j (roots j) ((members i _).mp onJ) (based j)
  have onto : Function.Surjective component := by
    intro K
    induction K using ConnectedComponent.ind with
    | h v =>
      obtain ⟨j,hj⟩ := cover v.val v.property
      refine ⟨j,?_⟩
      exact ((members j _).mpr hj).2.symm
  calc
    Nat.card (C.bicoloredSubgraph a b).ConnectedComponent = Nat.card J :=
      (Nat.card_congr (Equiv.ofBijective component ⟨injective,onto⟩)).symm
    _ = Fintype.card J := Nat.card_eq_fintype_card

end
end SimpleGraph.Coloring
