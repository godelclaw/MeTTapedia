import Mettapedia.Combinatorics.WitnessRigidity.SharpPairsRoot

/-!
# An array criterion for arbitrary positive codimension

The selected columns must be in general position. Every other
selection of the same size must contain one basis.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SharpPairs
open Finset Matrix MvPolynomial PrimitiveRows WideMinors GenericCompletion LaminarMinors AssignmentTrace TightWeights
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

open ReachableRows MonomialChart DisjointCosets

variable [Field K] {V : Submodule K (J → K)} {j : Fin r → J}

def ArrayTest (K : Type*) [Field K] (a : ℕ) (j : Fin r → J) :=
  a ≤ r ∧ Function.Injective j ∧
  ∃ D : Table a J K, (0 < a → ∃ i, D i = 1) ∧ (∀ i, binary (D i)) ∧
    (∀ c : Fin a → Fin r, Function.Injective c → minors D (j ∘ c) ≠ 0) ∧
    ∀ l : Fin r → J, Function.Injective l →
      ∃ c : Fin a → Fin r, Function.Injective c ∧ minors D (l ∘ c) ≠ 0

def Spark (A : Table r J (Poly σ K)) :=
  ∀ l, Function.Injective l → minors A l ≠ 0

def Realized (K : Type*) [Field K] (a : ℕ) (j : Fin r → J) [Fintype J] :=
  ∃ U : Labels r J → Set (Fin r × J), Pairwise (fun i l => Disjoint (U i) (U l)) ∧
    Laminar U ∧ Rectangles U ∧ Spark (board K U) ∧
    WideMinors.count (board K U) = a ∧ Attains (board K U) j ∧ Large (board K U)

theorem contains_basis (room : a ≤ r) {B : Table a J K}
    (span : Submodule.span K (Set.range fun i => B i) = V)
    (dim : Module.finrank K V = a) (pos : 0 < profile V j) :
    ∃ c : Fin a → Fin r, Function.Injective c ∧ minors B (j ∘ c) ≠ 0 := by
  obtain ⟨s,_,card⟩ := exists_subset_card_eq
    (show a ≤ (univ : Finset (Fin r)).card by simpa)
  let e := Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans card)
  let w := fun i : s => B (e i)
  have sp : V = Submodule.span K (Set.range fun i : s => pad w i.val) := by
    rw [pad_span,show w = (fun i => B i) ∘ e from rfl,e.surjective.range_comp,span]
  rw [profile,dim] at pos
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_mul_pos_right pos)
  obtain ⟨mem,free⟩ := mem_filter.mp hx
  obtain ⟨c,hc,rfl⟩ := label x (mem_powersetCard.mp mem).2
  exact ⟨c,hc,(free_iff e B (pad_row w) hc).mp ((independent_iff sp j _).mp free)⟩

theorem empty (K : Type*) [Field K] (inj : Function.Injective j) : ArrayTest K 0 j := by
  refine ⟨Nat.zero_le _,inj,0,by simp,fun i => Fin.elim0 i,?_,?_⟩
  · intro c _
    simp [minors]
  intro l _
  exact ⟨Fin.elim0,fun i => Fin.elim0 i,by simp [minors]⟩

end Mettapedia.Combinatorics.WitnessRigidity.SharpPairs
