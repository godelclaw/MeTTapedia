import Mettapedia.Combinatorics.WitnessRigidity.MarkedWidthClassification

/-!
# Transfer to proper colourings across the actual cut
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MarkedWidth
open Finset DynamicCover Profile ForestCut MarkedLists MarkedTable Priced
open scoped Classical

variable {V : Type} {E : V → V → Prop} {A s : Finset V} {v : V}
variable [Fintype V] {K : Type*} [Field K]
open TableRestriction
variable {X : Type} [Fintype X] {π : X → V}
variable (sym : Std.Symm E) (irr : ∀ i, ¬E i i)

def leafCut (π : X → V) (E : V → V → Prop) (sym : Std.Symm E) (irr : ∀ i, ¬E i i) :
    Graph where
  A := X
  B := V
  fa := inferInstance
  fb := inferInstance
  left _ _ := False
  right := E
  cross i v := π i = v
  sl := ⟨fun _ _ h => h⟩
  sr := sym
  il _ := id
  ir := irr

theorem leaf_relation :
    (leafCut π E sym irr).relation = leaves π (Proper E) := by
  funext x y
  apply propext
  constructor
  · intro h
    exact ⟨h.2.1,fun i => (h.2.2 i (π i) rfl).symm⟩
  rintro ⟨p,h⟩
  exact ⟨fun _ _ e => e.elim,p,fun i j e => by rw [← show π i = j from e]; exact (h i).symm⟩

variable (h : Marking π A)
include h

theorem reduction : Same (leafCut π E sym irr).relation (test A (Proper E)) := by
  rw [leaf_relation]
  exact h.same _

theorem volume :
    (leafCut π E sym irr).count ≤ 3^Fintype.card V * 2^A.card :=
  (reduction sym irr h).count.trans_le (count_max _ _)

theorem maximum :
    (leafCut π E sym irr).count = 3^Fintype.card V * 2^A.card ↔
      Safe E A ∧ DistinctGraph.Sparse E ∧ DistinctGraph.Bipartite E := by
  rw [Graph.count,(reduction sym irr h).count,full_iff,recover_iff irr sym]

theorem cut_binary (zero : (2:K) = 0) :
    (leafCut π E sym irr).cost K = capacity A ↔ Rooted E A := by
  rw [Graph.cost,(reduction sym irr h).rank,binary sym irr zero]

theorem cut_cost (two : (2:K) ≠ 0) :
    (leafCut π E sym irr).cost K = hits (Proper E) :=
  ((reduction sym irr h).rank K).trans (off_two two)

theorem cut_free :
    freeWidth (leafCut π E sym irr).relation univ = capacity A ↔ Rooted E A := by
  rw [(reduction sym irr h).free,free sym irr]

theorem cut_bound {L : Type*} [LinearOrder L] (p : (X → Colour) → L) :
    width (leafCut π E sym irr).relation (fixed p) univ ≤ capacity A := by
  have up := SpokeFit.ordered_bound (fits_table (ZMod 2) (leafCut π E sym irr).relation)
    (t := univ) p
  rw [(reduction sym irr h).rank] at up
  exact up.trans (rank_cap (by decide) _ _)

theorem cut_ordered {L : Type*} [LinearOrder L] (p : (X → Colour) → L) :
    width (leafCut π E sym irr).relation (fixed p) univ = capacity A ↔ Rooted E A := by
  constructor
  · intro eq
    apply (cut_binary sym irr h (by decide : (2:ZMod 2) = 0)).mp
    unfold Graph.cost
    refine le_antisymm ?_ (eq.symm.trans_le (SpokeFit.ordered_bound (fits_table _ _) p))
    rw [(reduction sym irr h).rank]
    exact rank_cap (by decide) _ _
  intro root
  exact le_antisymm (cut_bound sym irr h p)
    (((cut_free sym irr h).mpr root).symm.trans_le (price_mono _))

theorem cut_max_of_binary (zero : (2:K) = 0)
    (eq : (leafCut π E sym irr).cost K = capacity A) :
    (leafCut π E sym irr).count = 3^Fintype.card V * 2^A.card :=
  (reduction sym irr h).count.trans (rooted_max sym irr ((cut_binary sym irr h zero).mp eq))

end Mettapedia.Combinatorics.WitnessRigidity.MarkedWidth
