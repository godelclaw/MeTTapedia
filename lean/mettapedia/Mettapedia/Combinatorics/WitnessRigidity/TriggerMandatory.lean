import Mettapedia.Combinatorics.WitnessRigidity.TriggerSeparation

/-!
# The smallest filter preserving the optimum for a fixed set of coordinates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I}


def mandatory (V : Finset (Finset I)) (L : Finset I) :=
  L.powerset.filter fun D => ∃ T ∈ V, Disjoint T D

omit [Fintype I] in
theorem mem_mandatory {D : Finset I} :
    D ∈ mandatory V L ↔ D ⊆ L ∧ ∃ T ∈ V, Disjoint T D := by
  rw [mandatory,mem_filter,mem_powerset]

omit [Fintype I] in
theorem mandatory_in (V : Finset (Finset I)) (hl : L ⊆ S) :
    mandatory V L ⊆ S.powerset :=
  fun _ hd => mem_powerset.mpr ((mem_mandatory.mp hd).1.trans hl)

omit [Fintype I] in
theorem mandatory_agrees (V : Finset (Finset I)) (L : Finset I) :
    Agrees (mandatory V L) V L := by
  refine agrees_iff.mpr fun D hd => ?_
  rw [mem_mandatory,and_iff_left hd]

omit [Fintype I] in
theorem Agrees.needed (h : Agrees F V L) : mandatory V L ⊆ F := by
  intro D hd
  obtain ⟨hl,hm⟩ := mem_mandatory.mp hd
  exact (agrees_iff.mp h D hm).mpr hl

omit [Fintype I] in
theorem Separates.lower (h : Separates V L) : V.card ≤ (mandatory V L).card := by
  have he : V.image (L \ ·) ⊆ mandatory V L := by
    refine image_subset_iff.mpr fun T ht => mem_mandatory.mpr ?_
    exact ⟨sdiff_subset,T,ht,disjoint_sdiff_self_right⟩
  have hi : Set.InjOn (L \ ·) V := by
    intro T ht U hu hu'
    refine h ht hu ?_
    ext i
    have := Finset.ext_iff.mp hu' i
    simp only [mem_sdiff,mem_inter] at this ⊢
    tauto
  exact (card_image_iff.mpr hi) ▸ card_le_card he

theorem Separates.optimal (hv : V ⊆ S.powerset) (hl : L ⊆ S) (h : Separates V L) :
    possible S (mandatory V L) V = space S V :=
  (interval_extremizers (mandatory_in _ hl) hv).mpr ⟨L,hl,h,mandatory_agrees _ _⟩

theorem minimum_filter (hv : V ⊆ S.powerset) (k : ℕ) :
    (∃ F ⊆ S.powerset, possible S F V = space S V ∧ F.card ≤ k) ↔
      ∃ L ⊆ S, Separates V L ∧ (mandatory V L).card ≤ k := by
  constructor
  · rintro ⟨F,hf,he,hk⟩
    obtain ⟨L,hl,hs,ha⟩ := (interval_extremizers hf hv).mp he
    exact ⟨L,hl,hs,(card_le_card ha.needed).trans hk⟩
  rintro ⟨L,hl,hs,hk⟩
  exact ⟨_,mandatory_in V hl,hs.optimal hv hl,hk⟩

theorem enough_words (hf : F ⊆ S.powerset) (hv : V ⊆ S.powerset)
    (h : possible S F V = space S V) : V.card ≤ F.card := by
  obtain ⟨_,_,hs,ha⟩ := (interval_extremizers hf hv).mp h
  exact hs.lower.trans (card_le_card ha.needed)

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
