import Mettapedia.Combinatorics.WitnessRigidity.MarkedTableSplit

/-!
# All price levels and ordinary ranks reduce to unmarked tables
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MarkedTable
open Finset DynamicCover Profile MarkedLists TableRestriction
open scoped Classical

variable {V : Type*} {E : V → V → Prop} {A : Finset V}
variable {P : (V → Colour) → Prop} {y : V → Colour}
open TaggedWitness Priced


def group (P : (V → Colour) → Prop) (c : Tag A) (z : Tail A) := P (put c z)

noncomputable def demand (c : Tag A) (x : Tail A) : Menu A :=
  (put c x,fun _ => true)

theorem group_eq (P : (V → Colour) → Prop) (c : Tag A) :
    Same (TaggedWitness.slice (test A P) (tag A) c) (BinaryGrid.accept (group P c)) := by
  constructor
  · refine ⟨fun w => tail A w.1,tail A,fun w => allows w c,fun y => tag A y = c,?_⟩
    intro w y
    rw [TaggedWitness.slice,test_split,BinaryGrid.accept,group]
    by_cases eq : tag A y = c
    · subst c
      rw [put_back]
      tauto
    simp [eq]
  refine plain (demand c) (put c) ?_
  intro x z
  rw [TaggedWitness.slice,test_split,tag_put,tail_put]
  have ok : allows (demand c x) c := by simp [allows,demand,admits,entry,put]
  rw [and_iff_right ok]
  simp only [demand,tail_put,BinaryGrid.accept,group,true_and]

variable [Fintype V]

theorem split_rank (K : Type*) [Field K] (A : Finset V) (P : (V → Colour) → Prop) :
    (table K (test A P)).rank =
      ∑ c : Tag A, (table K (BinaryGrid.accept (group P c))).rank := by
  rw [(pins A P).rank K]
  exact sum_congr rfl fun c _ => (group_eq P c).rank K

theorem split_free (A : Finset V) (P : (V → Colour) → Prop) :
    freeWidth (test A P) univ =
      ∑ c : Tag A, freeWidth (BinaryGrid.accept (group P c)) univ := by
  rw [(pins A P).free]
  exact sum_congr rfl fun c _ => (group_eq P c).free

theorem split_ordered (L : Type*) [LinearOrder L] [Nonempty L] (A : Finset V)
    (P : (V → Colour) → Prop) :
    best L (test A P) univ =
      ∑ c : Tag A, best L (BinaryGrid.accept (group P c)) univ := by
  rw [(pins A P).best_eq]
  exact sum_congr rfl fun c _ => (group_eq P c).ordered L

theorem off_two {K : Type*} [Field K] (two : (2:K) ≠ 0) :
    (table K (test A P)).rank = hits P := by
  apply le_antisymm (rank_columns _ P (fun w z h => ((fits_table K _ w z).mp h).1))
  refine MenuForce.full_columns two (test A P) (fun x => (x,fun _ => false)) id P ?_
  intro x z hz
  simp [test,entry,admits,hz]

end Mettapedia.Combinatorics.WitnessRigidity.MarkedTable
