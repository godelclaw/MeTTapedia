import Mettapedia.Combinatorics.WitnessRigidity.TriggerPrefix

/-!
# When output columns force a large intersection at a common point
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger
open Finset CrossRead
open scoped Classical

noncomputable section

variable {Y O K : Type} {q t : ℕ} {S T : Finset Y}
variable {P : Finset Y → Prop}

/-- No cover of the set by at most q admissible pieces. -/
def ResistantSet (P : Finset Y → Prop) (q : ℕ) (S : Finset Y) :=
  ∀ C : Finset (Finset Y), C.card ≤ q → (∀ U ∈ C, P U) → ¬ S ⊆ C.biUnion id

/-- For every possible list there is a point where every incident
column has an inadmissible trace on the given set. -/
def Escape (P : Finset Y → Prop) (q : ℕ) (S : Finset Y) :=
  ∀ (K : Type) [Fintype K], Fintype.card K ≤ q → ∀ F : K → Finset Y,
    ∃ z ∈ S, ∀ k, z ∈ F k → ¬ P (S ∩ F k)

theorem ResistantSet.escape (h : ResistantSet P q S) : Escape P q S := by
  intro K _ hk F
  let C := (univ.image fun k => S ∩ F k).filter P
  have hc : C.card ≤ q :=
    (card_filter_le _ _).trans (card_image_le.trans (card_univ.trans_le hk))
  obtain ⟨z,hz,ho⟩ := not_subset.mp (h C hc (fun U hu => (mem_filter.mp hu).2))
  refine ⟨z,hz,fun k he hp => ho ?_⟩
  exact mem_biUnion.mpr ⟨S ∩ F k,mem_filter.mpr
    ⟨mem_image_of_mem _ (mem_univ k),hp⟩,mem_inter.mpr ⟨hz,he⟩⟩

theorem escape_iff (hp : Antitone P) : Escape P q S ↔ ResistantSet P q S := by
  refine ⟨fun h C hc ha hh => ?_,ResistantSet.escape⟩
  obtain ⟨z,hz,he⟩ := h C (by simpa) Subtype.val
  obtain ⟨U,hu,hz'⟩ := mem_biUnion.mp (hh hz)
  exact he ⟨U,hu⟩ hz' (hp inter_subset_right (ha U hu))

def SmallImage (p : Y → O) (t : ℕ) (U : Finset Y) := (U.image p).card ≤ t

theorem small_image (p : Y → O) (t : ℕ) : Antitone (SmallImage p t) :=
  fun _ _ h hu => (card_le_card (image_mono p h)).trans hu

theorem image_capacity {p : Y → O} (h : q*t < (S.image p).card) :
    ResistantSet (SmallImage p t) q S := by
  intro C hc hu hh
  have hs : S.image p ⊆ C.biUnion (fun U => U.image p) := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    obtain ⟨U,he,hm⟩ := mem_biUnion.mp (hh hz)
    exact mem_biUnion.mpr ⟨U,he,mem_image_of_mem _ hm⟩
  have hb := sum_le_sum (s := C) (f := fun U => (U.image p).card) (g := fun _ => t)
    (fun U hU => hu U hU)
  rw [sum_const,smul_eq_mul] at hb
  exact h.not_ge ((card_le_card hs).trans
    (card_biUnion_le.trans (hb.trans (Nat.mul_le_mul_right _ hc))))

theorem count_capacity (h : q*t < S.card) :
    ResistantSet (fun U => U.card ≤ t) q S := by
  have hp := image_capacity (p := id) (t := t) (q := q) (S := S) (by simpa)
  have he : SmallImage (id : Y → Y) t = (fun U => U.card ≤ t) := by
    funext U
    simp [SmallImage]
  rwa [he] at hp

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
