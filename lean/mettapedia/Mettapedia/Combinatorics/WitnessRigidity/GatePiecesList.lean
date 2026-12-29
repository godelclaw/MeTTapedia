import Mettapedia.Combinatorics.WitnessRigidity.GatePiecesCharge

/-!
# Short lists of gate pairs for every accepted assignment
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GatePieces
open Finset DynamicCover
open scoped Classical

noncomputable section

variable {I H : Type*} {k s b : ℕ} {D : DAG I H k} {x : I → Bool}
variable {g h t : H} {L R : List (H × H)} {i : I}

theorem Partial.both (hl : Partial D s h x L) (hr : Partial D s t x R)
    (hd : Disjoint (D.scope h) (D.scope t))
    (hw : ∀ i, i ∈ D.scope g ↔ i ∈ D.scope h ∨ i ∈ D.scope t)
    (ht : ∀ z, D.yes g z ↔ D.yes h z ∧ D.yes t z) : ∃ T, Partial D s g x T := by
  have he : D.scope g = D.scope h ∪ D.scope t := by ext i;rw [hw,mem_union]
  have hs : Disjoint (foot D L) (foot D R) := hd.mono hl.within hr.within
  have hu : region D g (L ++ R) = region D h L ∪ region D t R := by
    ext i
    simp only [region,he,foot_append,mem_sdiff,mem_union]
    constructor
    · rintro ⟨hl'|hr',hn⟩
      · exact Or.inl ⟨hl',fun hh => hn (Or.inl hh)⟩
      exact Or.inr ⟨hr',fun hh => hn (Or.inr hh)⟩
    rintro (⟨hi,hn⟩|⟨hi,hn⟩)
    · exact ⟨Or.inl hi,fun e => e.elim hn (fun h => disjoint_left.mp hd hi (hr.within h))⟩
    exact ⟨Or.inr hi,fun e => e.elim (fun h => disjoint_left.mp hd (hl.within h) hi) hn⟩
  apply finish (h := g) (hl.steps.append hr.steps hs) _ _ (Subset.refl _)
  · rw [hu,two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add hl.left hr.left)
  · intro z hz hready
    rw [hu] at hz
    exact (ht z).mpr ⟨hl.last z (fun i hi => hz i (mem_union_left _ hi))
      (fun p hp => hready p (List.mem_append_left _ hp)),
      hr.last z (fun i hi => hz i (mem_union_right _ hi))
      (fun p hp => hready p (List.mem_append_right _ hp))⟩
  · rw [foot_append,he]
    exact union_subset_union hl.within hr.within
  · rw [foot_append,card_union_of_disjoint hs,List.length_append,mul_add]
    exact Nat.add_le_add hl.spent hr.spent

theorem decompose (hs : k ≤ 2*s) (g : H) (hy : D.yes g x) :
    ∃ L, Partial D s g x L := by
  induction g using WellFounded.induction (measure D.level).wf with
  | h g ih =>
    cases D.rules g with
    | leaf hl hr => exact leaf hs hl hr hy
    | choice choose =>
      obtain ⟨h,lt,sub,good,pass⟩ := choose x hy
      obtain ⟨_,hh⟩ := ih h lt good
      exact hh.choose sub pass
    | both h t lh lt hd hw ht =>
      obtain ⟨a,b⟩ := (ht x).mp hy
      obtain ⟨_,hl⟩ := ih h lh a
      obtain ⟨_,hr⟩ := ih t lt b
      exact hl.both hr hd hw ht

theorem Partial.short (h : Partial D s g x L) :
    (s+1) * L.length ≤ (D.scope g).card := h.spent.trans (card_le_card h.within)

end

end Mettapedia.Combinatorics.WitnessRigidity.GatePieces
