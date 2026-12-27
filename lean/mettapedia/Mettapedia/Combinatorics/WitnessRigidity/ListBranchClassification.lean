import Mettapedia.Combinatorics.WitnessRigidity.ListBranchSparse
import Mettapedia.Combinatorics.WitnessRigidity.ForestCutClassification

/-!
# Which cuts attain the maximum number of distinct nonzero rows?
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ListBranch
open Finset DynamicCover Profile MenuForce ForestCut CycleLists DistinctGraph ListObstruction
open scoped Classical

variable {V : Type*} {E : V → V → Prop} {p q r t : List V} {u v w : V}
variable {l : List V} {s : Finset V}

variable {U : Type} [Fintype U] {G : U → U → Prop}
variable (sym : Std.Symm G) (irr : ∀ i, ¬G i i) (a b : ℕ)

theorem maximum :
    (corona G sym irr a b).count = 3^Fintype.card U ↔ Sparse G ∧ Bipartite G :=
  (maximum_iff sym irr a b).trans (exact_iff sym irr)

theorem maximum_rows (sym : Std.Symm G) (irr : ∀ i, ¬G i i) :
    distinct (Row G) = 3^Fintype.card U ↔ Sparse G ∧ Bipartite G := by
  rw [← count_eq sym irr 0 0,maximum]

theorem maximum_and_loss {K : Type*} [Field K] (zero : (2:K) = 0) :
    (corona G sym irr a b).count = 3^Fintype.card U ∧
      (corona G sym irr a b).cost K < 2^Fintype.card U ↔
      Sparse G ∧ Bipartite G ∧ Circuit G := by
  have loss : (corona G sym irr a b).cost K < 2^Fintype.card U ↔ Circuit G := by
    refine ⟨fun h => ?_,fun h => h.loss sym irr a b zero⟩
    by_contra no
    exact h.ne ((binary_iff sym irr a b zero).mpr ((no_cycle sym irr).mpr no))
  rw [maximum,loss,and_assoc]

theorem maximum_of_rank {K : Type*} [Field K] (zero : (2:K) = 0)
    (rank : (corona G sym irr a b).cost K = 2^Fintype.card U) :
    (corona G sym irr a b).count = 3^Fintype.card U := by
  have forest := (binary_iff sym irr a b zero).mp rank
  apply (maximum sym irr a b).mpr
  refine ⟨?_,BinaryGrid.all_lists sym irr a b zero rank (fun _ => 2)⟩
  intro s core v hv
  obtain ⟨i,hi,leaf⟩ := forest s ⟨v,hv⟩
  obtain ⟨j,hj,e,_⟩ := core i hi i
  obtain ⟨k,hk,f,diff⟩ := core i hi j
  exact False.elim (diff (leaf k hk f j hj e))

end Mettapedia.Combinatorics.WitnessRigidity.ListBranch
