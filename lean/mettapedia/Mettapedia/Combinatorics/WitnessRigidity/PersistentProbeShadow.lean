import Mettapedia.Combinatorics.WitnessRigidity.PersistentProbeCore

/-!
# Every t-set of a deficient edge is observed, with sharp local degree bounds
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
open Finset
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {H G W : Finset (Finset I)} {C : Finset I → Finset I} {D N : ℕ}

variable {F : QueryTree I Bool Bool d}


def tight (H : Finset (Finset I)) (R : Finset I) (t : ℕ) :=
  H.filter fun E => (E ∩ R).card = 2*t

def shadow (H : Finset (Finset I)) (R : Finset I) (t : ℕ) :=
  (tight H R t).biUnion fun E => (E ∩ R).powersetCard t

theorem mem_tight : E ∈ tight H R t ↔ E ∈ H ∧ (E ∩ R).card = 2*t := mem_filter

theorem mem_shadow : A ∈ shadow H R t ↔
    ∃ E ∈ tight H R t, A ⊆ E ∩ R ∧ A.card = t := by
  simp only [shadow,mem_biUnion,mem_powersetCard]

theorem shadow_info (ha : A ∈ shadow H R t) : A ⊆ R ∧ A.card = t := by
  obtain ⟨_,_,hs,hc⟩ := mem_shadow.mp ha
  exact ⟨hs.trans inter_subset_right,hc⟩

theorem Core.observed (h : Correct H t F) (hr : Core F t D R) (ha : A ∈ shadow H R t) :
    A ⊆ path F A := by
  obtain ⟨_,he,hs,hc⟩ := mem_shadow.mp ha
  obtain ⟨he,hc'⟩ := mem_tight.mp he
  exact hr.reached h he hc' hs hc

/-- Only the paths of the displayed words have to be short. -/
theorem local_count (F : QueryTree I Bool Bool d) (B : Finset I)
    (h : ∀ A ∈ G, A.card = t ∧ B ⊆ A ∧ A ⊆ path F A ∧ (path F A).card ≤ D) :
    G.card ≤ (D-B.card).choose (t-B.card) := by
  obtain ⟨_,W,hw⟩ := inventory F (t-B.card) (D-B.card) (Subset.refl B)
  suffices hs : G ⊆ W.image (B ∪ ·) from
    (card_le_card hs).trans (card_image_le.trans hw.count)
  intro A ha
  obtain ⟨hc,hs,hq,hd⟩ := h A ha
  have he : B ∪ (A \ B) = A := by
    ext i
    simp only [mem_sdiff,mem_union]
    have := @hs i
    tauto
  refine mem_image.mpr ⟨A \ B,hw.list _ ?_ ?_ ?_,he⟩
  · rw [card_sdiff_of_subset hs,hc]
  · rw [he,card_sdiff_of_subset (hs.trans hq)]
    omega
  rw [he]
  exact sdiff_subset_sdiff hq (Subset.refl _)

theorem Core.codegree (h : Adaptive H t D F) (hr : Core F t D R) (B : Finset I) :
    ((shadow H R t).filter fun A => B ⊆ A).card ≤ (D-B.card).choose (t-B.card) := by
  apply local_count F B
  intro A ha
  obtain ⟨ha,hs⟩ := mem_filter.mp ha
  have ht := (shadow_info ha).2
  exact ⟨ht,hs,hr.observed h.toCorrect ha,h.cost A ht.le⟩

theorem Core.count (h : Adaptive H t D F) (hr : Core F t D R) :
    (shadow H R t).card ≤ D.choose t := by
  simpa using hr.codegree h ∅

end

end Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
