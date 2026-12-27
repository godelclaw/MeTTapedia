import Mettapedia.Combinatorics.WitnessRigidity.MarkedTableRank

/-!
# Full binary rank forces a forest with at most one mark in each tree
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MarkedTable
open Finset DynamicCover Profile MarkedLists TableRestriction
open scoped Classical

variable {V : Type} {E : V → V → Prop} {A : Finset V}
variable {P : (V → Colour) → Prop} {y : V → Colour}
open ForestCut
variable {K : Type*} [Field K]

def induced (E : V → V → Prop) (A : Finset V) (x y : Rest A) := E x y

theorem on_rest {c : Tag A} {z : Tail A} (h : group (Proper E) c z) :
    Proper (induced E A) z := by
  intro i j e
  have good : Proper E (put c z) := h
  have ne : tail A (put c z) i ≠ tail A (put c z) j := good i j e
  rwa [tail_put] at ne

theorem lift_forest (h : Safe E A) (tree : Forest (induced E A)) : Rooted E A := by
  intro s ne
  by_contra! no
  have out := h s no
  let t : Finset (Rest A) := s.subtype fun i => i ∉ A
  have keep (i) (hi : i ∈ s) : (⟨i,out i hi⟩ : Rest A) ∈ t := by simp [t,hi]
  obtain ⟨i,hi⟩ := ne
  obtain ⟨v,hv,leaf⟩ := tree t ⟨_,keep i hi⟩
  have mem : v.val ∈ s := by simpa [t] using hv
  apply no v mem
  refine ⟨?_,fun m => (v.property m).elim⟩
  intro u hu a w hw b
  exact congrArg Subtype.val (leaf _ (keep u hu) a _ (keep w hw) b)

variable [Fintype V] (sym : Std.Symm E) (irr : ∀ i, ¬E i i)
include sym irr

theorem forest_of_group (zero : (2:K) = 0) {c : Tag A}
    (h : BinaryGrid.Determines K (group (Proper E) c)) : Forest (induced E A) := by
  have sym' : Std.Symm (induced E A) := ⟨fun _ _ => sym.symm _ _⟩
  have irr' : ∀ i, ¬ induced E A i i := fun i => irr i
  apply (determination_iff zero sym' irr').mp
  intro f hf off
  exact h f hf fun z hz => off z (on_rest hz)

theorem rooted_of_rank (zero : (2:K) = 0)
    (full : (table K (test A (Proper E))).rank = capacity A) : Rooted E A :=
  lift_forest ((extend_of_rank zero full).safe irr)
    (forest_of_group sym irr zero ((rank_iff zero).mp full fun _ => 0))

end Mettapedia.Combinatorics.WitnessRigidity.MarkedTable
