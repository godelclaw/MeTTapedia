import Mettapedia.Combinatorics.WitnessRigidity.TriggerSections

/-!
# The three lifts of a column test
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

def nextTest (H : Finset I → Prop) (i : I) (E : Finset I) := H (insert i E)

def allowance (F : Finset (Finset I)) (H : Finset I → Prop) (i : I) (x : Pair I) :=
  mark (Good (front F i ∪ back F i) H x) + mark (Good (front F i) H x) +
  mark (Good (front F i ∩ back F i) (nextTest H i) x)

theorem passive_put (hi : x i = none) (a : Option Bool) :
    passive (put i a x) = if a = some false then insert i (passive x) else passive x := by
  ext j
  by_cases hj : j = i
  · subst j
    split_ifs with h <;> simp [mem_passive,hi,h]
  split_ifs <;> simp [mem_passive,put_other hj,hj]

theorem row (F : Finset (Finset I)) (H : Finset I → Prop) (hx : x i = none) :
    line (Good F H) i x =
      mark (passive x ∈ front F i ∧ H (hits (front F i ∪ back F i) (active x))) +
      mark (passive x ∈ front F i ∧ H (hits F (insert i (active x)))) +
      mark (passive x ∈ back F i ∧ H (hits (front F i ∪ back F i) (active x))) := by
  have ha : i ∉ active x := by simp [mem_active,hx]
  have hd : i ∉ passive x := by simp [mem_passive,hx]
  simp only [line,Good,passive_put hx,active_put hx,mem_front,mem_back]
  simp [hd,ignore ha F]

theorem apart_of_passive (h : passive x ∈ F) : apart F (active x) :=
  ⟨_,h,disjoint_left.mpr fun _ hi hu => mem_compl.mp (disjoint x hu) hi⟩

omit [Fintype I] in
theorem next_anti (hh : Antitone H) (i : I) : Antitone (nextTest H i) :=
  fun _ _ h => hh (insert_subset_insert _ h)

omit [Fintype I] in
theorem narrowing (hh : Antitone H) (he : apart (back F i) E)
    (hu : H (hits F (insert i E))) : nextTest H i (hits (front F i ∩ back F i) E) :=
  hh (insert_subset (insert_back he)
    ((hits_mono inter_subset_left _).trans (insert_front _ _ _))) hu

omit [Fintype I] in
theorem count_le (p q : Prop) (h : p → q) : mark p ≤ mark q := by
  unfold mark
  split_ifs <;> grind

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
