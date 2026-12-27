import Mettapedia.Combinatorics.WitnessRigidity.TwoPricePatterns

/-!
# A checked two-level triangle on the four-cycle
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoPrice
open Finset DynamicCover Profile ForestCut DistinctGraph MarkedLists MarkedTable MarkedWidth MarkedVolume Priced TaggedWitness
open scoped Classical

variable {V : Type} {E : V → V → Prop} {A s t : Finset V} {v : V}

def query : Fin 15 → Fin 4 → Colour :=
  ![![0,0,0,0],![0,0,0,2],![0,0,1,1],![0,0,1,2],![0,2,1,1],
    ![1,0,0,1],![1,0,0,2],![1,1,1,1],![1,2,0,1],![1,2,1,1],
    ![1,2,0,2],![2,2,0,0],![2,2,0,2],![2,1,1,2],![2,2,1,2]]

def reply : Fin 15 → Fin 4 → Colour :=
  ![![1,2,1,2],![1,2,1,0],![1,2,0,2],![2,1,0,1],![1,0,2,0],
    ![0,2,1,2],![0,1,2,1],![0,2,0,2],![2,0,1,0],![0,1,0,2],
    ![2,0,2,1],![1,0,1,2],![1,0,1,0],![0,2,0,1],![0,1,0,1]]

def level (i : Fin 15) : Fin 2 := if i.val < 10 then 0 else 1

theorem closed (i : Fin 15) :
    reply i 0 ≠ reply i 1 ∧ reply i 1 ≠ reply i 2 ∧
    reply i 2 ≠ reply i 3 ∧ reply i 3 ≠ reply i 0 := by
  decide +revert

theorem diagonal (i j : Fin 15) (le : level i ≤ level j) :
    (reply j 0 ≠ query i 0 ∧ reply j 1 ≠ query i 1 ∧
     reply j 2 ≠ query i 2 ∧ reply j 3 ≠ query i 3) ↔ i = j := by
  decide +revert

theorem square {l : List V} (sym : Std.Symm E) (thin : Thin E s) (nd : l.Nodup)
    (len : l.length = 4) (h : Closed E l) (sub : l.toFinset ⊆ s) (A : Finset V) :
    ∃ m : Witness E A l.toFinset, m.size = 15 := by
  obtain ⟨a,b,c,d,rfl⟩ := List.length_eq_four.mp len
  let loc : V → Fin 4 := fun v => if v = a then 0 else if v = b then 1 else if v = c then 2 else 3
  have ne := nd
  simp at ne
  have ha : loc a = 0 := by simp [loc]
  have hb : loc b = 1 := by simp [loc,Ne.symm ne.1.1]
  have hc : loc c = 2 := by simp [loc,Ne.symm ne.1.2.1,Ne.symm ne.2.1.1]
  have hd : loc d = 3 := by simp [loc,Ne.symm ne.1.2.2,Ne.symm ne.2.1.2,Ne.symm ne.2.2]
  have ok (i) : Closed (Diff (reply i ∘ loc)) [a,b,c,d] := by
    simpa [Closed,Diff,ha,hb,hc,hd,List.isChain_cons_cons] using closed i
  let m : Witness E A [a,b,c,d].toFinset := {
    I := Fin 15
    fi := inferInstance
    price := level
    word := fun i => reply i ∘ loc
    lists := fun i => MarkedLists.pairs (query i ∘ loc)
    valid := fun _ => pairs_valid _ _
    proper := fun i u hu v hv e =>
      (thin.control sym nd (by simp) h (ok i) sub u hu v (sub hv) e).2.elim id Ne.symm
    diag := by
      intro i j le
      simpa [MarkedLists.pairs,admits,ha,hb,hc,hd] using diagonal i j le }
  exact ⟨m,Fintype.card_fin 15⟩

end Mettapedia.Combinatorics.WitnessRigidity.TwoPrice
