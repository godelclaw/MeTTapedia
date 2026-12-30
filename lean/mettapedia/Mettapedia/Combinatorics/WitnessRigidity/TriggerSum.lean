import Mettapedia.Combinatorics.WitnessRigidity.TriggerSlack

/-!
# A recursive inequality for the complete column score
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

def combined (S : Finset I) (F : Finset (Finset I)) (H : Finset I → Prop) (i : I) :=
  total S (front F i ∪ back F i) H + total S (front F i) H +
    total S (front F i ∩ back F i) (nextTest H i)

theorem split_total (hi : i ∉ S) (hh : Antitone H) (F : Finset (Finset I)) :
    total (insert i S) F H ≤ combined S F H i ∧
    (total (insert i S) F H = combined S F H i ↔ Clean S F H i) := by
  have hw (x) (hx : x ∈ cube S) := (row_control hh F (mem_cube.mp hx _ hi)).1
  have he : combined S F H i = ∑ x ∈ cube S, allowance F H i x := by
    simp only [combined,total,as_sum,allowance,sum_add_distrib]
  rw [he,total,count_lines hi]
  exact ⟨sum_le_sum hw,sum_eq_sum_iff_of_le hw⟩

theorem split_best (hi : i ∉ S) (H : Finset I → Prop) :
    best (insert i S) H = best S H + best S H + best S (nextTest H i) := by
  rw [best,best,best,count_lines hi,as_sum,as_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  simp only [line,active_put (mem_cube.mp hx _ hi)]
  simp [nextTest,add_assoc,add_comm]

theorem total_le (S : Finset I) (F : Finset (Finset I)) (hh : Antitone H) :
    total S F H ≤ best S H := by
  induction S using Finset.induction_on generalizing H F with
  | empty =>
    rw [total,best,as_sum,as_sum]
    refine sum_le_sum fun x hx => count_le _ _ fun h => ?_
    have he := subset_empty.mp (active_in hx)
    rw [he]
    exact hh (empty_subset _) h.2
  | @insert i S hi ih =>
    rw [split_best hi]
    apply (split_total hi hh F).1.trans
    exact Nat.add_le_add (Nat.add_le_add (ih _ hh) (ih _ hh)) (ih _ (next_anti hh i))

structure Optimal (S : Finset I) (F : Finset (Finset I)) (H : Finset I → Prop) : Prop where
  inside : F ⊆ S.powerset
  size : total S F H = best S H

structure Exact (S : Finset I) (F : Finset (Finset I)) (H : Finset I → Prop) (i : I) : Prop where
  full : Optimal S (front F i ∪ back F i) H
  low : Optimal S (front F i) H
  common : Optimal S (front F i ∩ back F i) (nextTest H i)
  clean : Clean S F H i

theorem Optimal.exact (h : Optimal (insert i S) F H) (hi : i ∉ S) (hh : Antitone H) :
    Exact S F H i := by
  have hu := smaller h.inside
  obtain ⟨hb,he⟩ := split_total hi hh F
  have ha := total_le S (front F i ∪ back F i) hh
  have hd := total_le S (front F i) hh
  have hc := total_le S (front F i ∩ back F i) (next_anti hh i)
  have ht := h.size
  rw [split_best hi] at ht
  unfold combined at hb he
  refine ⟨⟨hu,by omega⟩,⟨subset_union_left.trans hu,by omega⟩,
    ⟨(inter_subset_left.trans subset_union_left).trans hu,by omega⟩,he.mp (by omega)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
