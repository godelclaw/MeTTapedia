import Mettapedia.Combinatorics.WitnessRigidity.ListBranchSegment

/-!
# Returning to a visited vertex gives one of three obstructions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ListBranch
open Finset DynamicCover Profile MenuForce ForestCut CycleLists DistinctGraph ListObstruction
open scoped Classical

variable {V : Type*} {E : V → V → Prop} {p q r t : List V} {u v w : V}
variable {l : List V} {s : Finset V}

variable [Fintype V] (full : Exact E univ)

include full

theorem three (left : Seg E u q v) (right : Seg E u r v) (extra : Seg E u p v)
    (clean : (u::v::(q++r++p)).Nodup) (long : 1 ≤ q.length + r.length)
    (chord : p = [] → q ≠ [] ∧ r ≠ []) : False := by
  by_cases zero : p = []
  · have both := chord zero
    have swap : (q++r++p).Perm (p++q++r) := by
      rw [List.append_assoc p]
      exact List.perm_append_comm
    exact theta full extra left right both.1 both.2 ((swap.cons v |>.cons u).nodup clean)
  by_cases empty : r = []
  · have ne : q ≠ [] := by rintro rfl; simp [empty] at long
    have swap : (q++r++p).Perm (r++q++p) := List.perm_append_comm.append_right p
    exact theta full right left extra ne zero ((swap.cons v |>.cons u).nodup clean)
  exact theta full left right extra empty zero clean

theorem Walk.chord_return (sym : Std.Symm E) (cycle : Seg E u t u)
    (len : 2 ≤ t.length) (h : Walk E s u t p w) (old : w ∈ t) : False := by
  obtain ⟨i,j,rfl⟩ := List.append_of_mem old
  obtain ⟨left,right⟩ := cut cycle
  have move : (i++w::j).Perm (w::(i++j.reverse)) :=
    List.perm_middle.trans (((List.reverse_perm j).symm.append_left i).cons w)
  have good := (((move.append_right p).cons u).nodup h.clean)
  apply three full left (right.reverse sym) h.path good
  · simp only [List.length_append,List.length_cons] at len
    simp only [List.length_reverse]
    omega
  intro zero
  have pair := h.chord zero i j rfl
  exact ⟨pair.1,mt List.reverse_eq_nil_iff.mp pair.2⟩

theorem Walk.back (irr : ∀ i, ¬E i i) (cycle : Seg E u t u)
    (len : 2 ≤ t.length) (h : Walk E s u t p w) (old : w ∈ p) : False := by
  obtain ⟨i,j,rfl⟩ := List.append_of_mem old
  obtain ⟨join,back⟩ := cut h.path
  have straight : Straight ((u::i)++w::j) w := h.straight
  have good := h.clean
  rw [← List.append_assoc] at good
  exact bridge full cycle join back len (length irr back straight)
    ((List.perm_middle.cons u).nodup good)

theorem Walk.base (irr : ∀ i, ¬E i i) (cycle : Seg E u t u)
    (len : 2 ≤ t.length) (h : Walk E s u t p u) : False :=
  figure full cycle h.path len (length (l := []) irr h.path h.straight) h.clean

end Mettapedia.Combinatorics.WitnessRigidity.ListBranch
