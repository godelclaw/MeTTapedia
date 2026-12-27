import Mettapedia.Combinatorics.WitnessRigidity.RepeatChainStar

/-!
# All except one interval must contain the same read
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
open Finset
open scoped Classical

variable {A : Type*}

noncomputable section

/-- The exceptional letter a may occur anywhere. All other letters
apart from the pivot i occur strictly on both sides of that pivot. -/
def pivot (s : List A) :=
  ∃ (a i : A) (u v : List A), s = u ++ i :: v ∧ i ≠ a ∧ a ∈ s ∧
    ∀ j, j ≠ a → j ≠ i → j ∈ u ∧ j ∈ v

variable {s : List A}

theorem centre [Fintype A] (k : 2 ≤ Fintype.card A) (h : covers s)
    (m : meeting s) : pivot s := by
  obtain ⟨a,ma⟩ := m
  have two : 1 < #(univ : Finset A) := by rw [card_univ]; omega
  obtain ⟨x,_,y,_,n⟩ := one_lt_card.mp two
  let o := fun j => decide (j ≠ a)
  have ex : ∃ j, o j = true := by
    by_cases v : x = a
    · exact ⟨y,decide_eq_true (v ▸ n.symm)⟩
    exact ⟨x,decide_eq_true v⟩
  obtain ⟨u,i,v,e,hi,miss,full⟩ := earliest ex (s := s) (fun j _ => h j)
  have ni : i ≠ a := of_decide_eq_true hi
  refine ⟨a,i,u,v,e,ni,h a,?_⟩
  intro j na nj
  refine ⟨(List.mem_append.mp (full j (decide_eq_true na))).resolve_right
    (by simpa using nj),?_⟩
  by_contra absent
  exact (ma j i ⟨u,i :: v,e,by simp [nj,absent],miss⟩).elim na ni

theorem gap.separated {x y : A} {u v : List A} (g : gap (u ++ v) x y)
    (hx : x ∈ v) (hy : y ∈ u) : False := by
  obtain ⟨l,r,e,a,b⟩ := g
  rcases List.append_eq_append_iff.mp e with ⟨t,hl,_⟩ | ⟨t,_,hr⟩
  · exact b (hl.symm ▸ List.mem_append_left t hy)
  · exact a (hr.symm ▸ List.mem_append_right t hx)

theorem pivot.starred (p : pivot s) : covers s ∧ star s := by
  obtain ⟨a,i,u,v,rfl,ni,ha,t⟩ := p
  have full : covers (u ++ i :: v) := by
    intro x
    by_cases h : x = a
    · exact h.symm ▸ ha
    by_cases n : x = i
    · simp [n]
    exact List.mem_append_left _ (t x h n).1
  have block (x y) (g : gap (u ++ i :: v) x y)
      (hx : x = i ∨ x ∈ v) (hy : y = i ∨ y ∈ u) : False := by
    rcases hy with e|m
    · subst y
      have n := hx.resolve_left (g.ne full)
      have f : gap ((u ++ [i]) ++ v) x i := by simpa using g
      exact f.separated n (by simp)
    exact g.separated (List.mem_cons.mpr hx) m
  refine ⟨full,a,?_⟩
  rcases List.mem_append.mp ha with l|r
  · left
    intro x y g
    by_contra n
    apply block _ _ g
    · exact or_iff_not_imp_left.mpr fun h => (t _ n h).2
    · apply or_iff_not_imp_left.mpr
      intro h
      by_cases e : y = a
      · exact e.symm ▸ l
      exact (t _ e h).1
  right
  intro x y g
  by_contra n
  apply block _ _ g
  · by_cases e : x = a
    · exact e.symm ▸ List.mem_cons.mp r
    exact or_iff_not_imp_left.mpr fun h => (t _ e h).2
  exact or_iff_not_imp_left.mpr fun h => (t _ n h).1

theorem star.sufficient (c : covers s) (h : star s) : universal s := by
  obtain ⟨a,h⟩ := h
  intro o
  refine criterion.mpr ⟨c,fun e => List.not_mem_nil (e ▸ c a),fun _ => ?_⟩
  rcases h with l|r
  · refine ⟨o a,(before_iff c).mpr ?_⟩
    rintro ⟨x,y,g,n,_⟩
    exact n (congrArg o (l x y g))
  refine ⟨!o a,(before_iff c).mpr ?_⟩
  rintro ⟨x,y,g,_,e⟩
  rw [r x y g] at e
  simp at e

theorem pivot.universal (p : pivot s) : universal s :=
  p.starred.2.sufficient p.starred.1

theorem characterization [Fintype A] (k : 4 ≤ Fintype.card A) :
    universal s ↔ pivot s :=
  ⟨fun w => centre (by omega) (criterion.mp (w (fun _ => true))).1
    (common_end k w).meeting_point,pivot.universal⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
