import Mettapedia.Combinatorics.WitnessRigidity.WitnessCutClose

/-!
# Cutting an arbitrary formula without charging repeated leaves
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
open Finset CrossRead ProbeProjection Isolation SkipLaw SkipEdge SkipTrace SkipSparse SkipLoad PrefixFormula PrefixFormula.Form ProbeProjection.Rows
open scoped Classical

noncomputable section

variable {I Y K : Type*} {U B Z : Finset I} {x z : Bits I} {a b : Scheme Y I}
variable {r t s n : ℕ}

variable {p q : Panel I Y} {y : Finset I → Bits I} {w : Bits Y}


variable {c : Scheme Y I}

theorem Positioned.split (h : Positioned c B U)
    (hs : scope c = scope a ∪ scope b) :
    Positioned a (B ∪ scope b) (U ∩ scope a) ∧
    Positioned b (B ∪ scope a) (U \ scope a) := by
  obtain ⟨hl,hr⟩ := h
  rw [hs] at hl hr
  refine ⟨⟨inter_subset_right,?_⟩,⟨?_,?_⟩⟩
  · intro i hi
    rcases mem_union.mp (hr (mem_union_left _ hi)) with hu|hb
    · exact mem_union_left _ (mem_inter.mpr ⟨hu,hi⟩)
    exact mem_union_right _ (mem_union_left _ hb)
  · intro i hi
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hi
    exact (mem_union.mp (hl hu)).resolve_left hn
  · intro i hi
    rcases mem_union.mp (hr (mem_union_right _ hi)) with hu|hb
    · by_cases ha : i ∈ scope a
      · exact mem_union_right _ (mem_union_right _ ha)
      exact mem_union_left _ (mem_sdiff.mpr ⟨hu,ha⟩)
    exact mem_union_right _ (mem_union_left _ hb)

theorem divide_node (hu : Positioned c B U) (hn : Narrow r c B)
    (hc : c.uses = a.uses ++ b.uses) {op : Bool → Bool → Bool}
    (ho : ∀ x w, evalAt c x w = op (evalAt a x w) (evalAt b x w))
    (hl : Positioned a (B ∪ scope b) (U ∩ scope a) →
      Divided a (B ∪ scope b) (U ∩ scope a) r t)
    (hr : Positioned b (B ∪ scope a) (U \ scope a) →
      Divided b (B ∪ scope a) (U \ scope a) r t) : Divided c B U r t := by
  obtain ⟨ha,hb⟩ := hu.split (a := a) (b := b) (by simp [scope,hc])
  obtain ⟨p,hp,hp'⟩ := hl ha
  obtain ⟨q,hq,hq'⟩ := hr hb
  have hd : Disjoint (U ∩ scope a) (U \ scope a) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_inter.mp h).2
  have he : U ∩ scope a ∪ (U \ scope a) = U := by ext; simp; tauto
  apply (hp.combine hq hd he hc ho).divide hu hn
  have hs : U \ (p.combine q).closed ⊆ ((U ∩ scope a) \ p.closed) ∪
      ((U \ scope a) \ q.closed) := by
    intro i hi
    simp only [Panel.combine,mem_sdiff,mem_union,mem_inter] at hi ⊢
    tauto
  exact (card_le_card hs).trans ((card_union_le _ _).trans (by omega))

theorem divide (ht : 0 < t) (hn : Narrow r a B) (hu : Positioned a B U) :
    Divided a B U r t := by
  induction a generalizing U B with
  | atom => exact divide_leaf (by simp [scope]) ht hu
  | bit c => exact divide_leaf (by cases c <;> simp [scope]) ht hu
  | neg a ih =>
    obtain ⟨p,hp,he⟩ := ih hn.2 ⟨hu.sub,hu.rest⟩
    exact ⟨p,hp.neg,he⟩
  | meet a b ih ig =>
    exact divide_node (op := Bool.and) hu hn (uses_meet a b) (fun _ _ => rfl)
      (ih hn.2.1) (ig hn.2.2)
  | join a b ih ig =>
    exact divide_node (op := Bool.or) hu hn (uses_join a b) (fun _ _ => rfl)
      (ih hn.2.1) (ig hn.2.2)

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
