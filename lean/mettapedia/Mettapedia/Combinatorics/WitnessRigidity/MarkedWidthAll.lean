import Mettapedia.Combinatorics.WitnessRigidity.MarkedWidthReach

/-!
# A sharp comparison depending only on the components without marks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MarkedWidth
open Finset DynamicCover Profile ForestCut MarkedLists MarkedTable Priced
open scoped Classical

variable {V : Type} {E : V → V → Prop} {A s : Finset V} {v : V}
variable [Fintype V] {K : Type*} [Field K]
open TableRestriction
variable {X : Type} [Fintype X] {π : X → V}
variable (sym : Std.Symm E) (irr : ∀ i, ¬E i i)
open MenuForce
variable (h : Marking π A)
include h

theorem enough (reach : Reaches E (A ∪ s)) :
    2^s.card * hits (Proper E) ≤ 3^s.card * freeWidth (leafCut π E sym irr).relation univ := by
  rw [(reduction sym irr h).free]
  exact MarkedWidth.reach reach (fun _ x => x)

theorem all_rank (reach : Reaches E A) (L : Type*) [Field L] :
    (leafCut π E sym irr).cost L = hits (Proper E) :=
  ((reduction sym irr h).rank L).trans (rank_all reach (fun _ x => x) L)

theorem all_width (reach : Reaches E A) {L : Type*} [LinearOrder L]
    (p : (X → Colour) → L) :
    width (leafCut π E sym irr).relation (fixed p) univ = hits (Proper E) := by
  refine le_antisymm ?_ (le_trans ?_ (price_mono _))
  · exact (SpokeFit.ordered_bound (fits_table ℚ _) p).trans_eq (all_rank sym irr h reach ℚ)
  rw [(reduction sym irr h).free]
  exact covered reach (fun _ x => x)

theorem all_forced (reach : Reaches E A) {B : Type*} [Preorder B]
    (p : (X → Colour) → (V → Colour) → B) :
    hits (Proper E) ≤ width (leafCut π E sym irr).relation p univ :=
  (all_width sym irr h reach (fun _ => (0:ℕ))).symm.trans_le (price_mono p)

theorem marked_forest (tree : Rooted E A) (reach : Reaches E A) (L : Type*) [Field L] :
    (leafCut π E sym irr).count = 3^Fintype.card V * 2^A.card ∧
    (leafCut π E sym irr).cost L = capacity A ∧ hits (Proper E) = capacity A := by
  have two := (cut_binary sym irr h (by decide : (2:ZMod 2) = 0)).mpr tree
  have full := (all_rank sym irr h reach (ZMod 2)).symm.trans two
  exact ⟨cut_max_of_binary sym irr h (by decide) two,(all_rank sym irr h reach L).trans full,full⟩

end Mettapedia.Combinatorics.WitnessRigidity.MarkedWidth
