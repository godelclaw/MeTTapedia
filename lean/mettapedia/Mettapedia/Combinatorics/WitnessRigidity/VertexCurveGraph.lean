import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveTransversal

/-!
# A nearest graph of a function can be chosen independently over each trace
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

open scoped symmDiff
variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}

variable {J K : Finset I}

variable {Z U V W : Finset I}


theorem graph (hr : R ⊆ S) (f : Finset I → Finset I)
    (hs : ∀ D ⊆ R, f D ⊆ S) (hd : ∀ D ⊆ R, f D ∩ R = D) :
    Transversal S R (R.powerset.image f) := by
  refine ⟨hr,image_subset_iff.mpr fun _ hm => mem_powerset.mpr (hs _ (mem_powerset.mp hm)),?_,?_⟩
  · intro D hm
    exact ⟨_,mem_image_of_mem f (mem_powerset.mpr hm),(inter_comm _ _).trans (hd _ hm)⟩
  rw [card_image_iff.mpr,card_powerset]
  exact fun A ha B hb h => (hd A (mem_powerset.mp ha)).symm.trans
    ((congrArg (· ∩ R) h).trans (hd B (mem_powerset.mp hb)))

theorem nearest_graph (hf : F ⊆ S.powerset) (hr : R ⊆ S) :
    ∃ G, Transversal S R G ∧
      F.card + 2^R.card = distance F G + 2 * (restrictTo R F).card := by
  have hh (D : Finset I) (hd : D ⊆ R) :
      ∃ T ⊆ S, T ∩ R = D ∧ (D ∈ restrictTo R F → T ∈ F) := by
    by_cases hw : D ∈ restrictTo R F
    · obtain ⟨T,ht,he⟩ := mem_image.mp hw
      exact ⟨T,mem_powerset.mp (hf ht),he,fun _ => ht⟩
    exact ⟨D,hd.trans hr,inter_eq_left.mpr hd,fun h => (hw h).elim⟩
  choose! f hs he ht using hh
  have h := graph hr f hs he
  refine ⟨_,h,(h.tight _).mpr (Subset.antisymm ?_ (image_mono _ inter_subset_left))⟩
  intro D hd
  have hu := restricted_in R F hd
  have hx := mem_powerset.mp hu
  exact mem_image.mpr ⟨_,mem_inter.mpr ⟨ht D hx hd,mem_image_of_mem f hu⟩,he D hx⟩

theorem mem_face : D ∈ face Z R ↔ D ∆ Z ⊆ R := by
  rw [face,mem_shift,mem_powerset]

theorem face_graph (hz : Z ⊆ S) (hr : R ⊆ S) :
    Transversal S R (face Z R) := by
  refine ⟨hr,shift_sub (supported_on (Subset.refl _) hr) hz,?_,?_⟩
  · intro D hd
    refine ⟨D ∪ (Z \ R),mem_face.mpr ?_,?_⟩
    · intro i hi
      simp only [mem_symmDiff,mem_union,mem_sdiff] at hi
      grind
    ext
    simp only [mem_inter,mem_union,mem_sdiff]
    grind
  rw [face,shift_size,card_powerset]

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
