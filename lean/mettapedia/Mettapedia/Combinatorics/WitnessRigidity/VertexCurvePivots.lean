import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveCoset

/-!
# Every binary affine family is a graph over some set of sites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

open scoped symmDiff
variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}

variable {J K : Finset I}

variable {Z U V W : Finset I}

variable {l r : ℕ}

variable {X A C : Finset I}


theorem intersect_add (A B R : Finset I) : (A ∆ B) ∩ R = (A ∩ R) ∆ (B ∩ R) := by
  ext
  simp only [mem_symmDiff,mem_inter]
  tauto

theorem Coset.shifts (h : Coset S G) (hd : D ∈ G)
    (hu : ∀ i ∈ R, ∃ A ∈ G, ∃ B ∈ G, (A ∆ B) ∩ R = {i}) (hx : X ⊆ R) :
    ∃ Y ∈ G, Y ∩ R = X ∆ (D ∩ R) := by
  induction X using Finset.induction_on with
  | empty => exact ⟨_,hd,by ext; simp [mem_symmDiff]⟩
  | @insert i X hi ih =>
    obtain ⟨Y,hy,he⟩ := ih ((subset_insert i X).trans hx)
    obtain ⟨A,ha,B,hb,hh⟩ := hu i (hx (mem_insert_self _ _))
    refine ⟨_,h.add ha hb hy,?_⟩
    rw [intersect_add,hh,he,← symmDiff_assoc,show ({i} : Finset I) ∆ X = insert i X by
      ext; simp only [mem_symmDiff,mem_singleton,mem_insert]; grind]

theorem Coset.pivots (h : Coset S G) : ∃ R, Transversal S R G := by
  obtain ⟨R,hr,hs,hh⟩ := minimal_sep h.sub
  obtain ⟨D,hd⟩ := h.nonempty
  have hw : G.Shatters R := by
    intro X hx
    obtain ⟨Y,hy,he⟩ := h.shifts hd hh (symmDiff_subset_union.trans
      (union_subset hx (show D ∩ R ⊆ R from inter_subset_right)))
    exact ⟨_,hy,by rw [inter_comm,he,symmDiff_symmDiff_cancel_right]⟩
  refine ⟨R,hr,h.sub,hw,?_⟩
  have hi : (restrictTo R G).card = G.card :=
    card_image_iff.mpr fun A ha B hb => hs A ha B hb
  rwa [trace_full.mp hw,card_powerset,eq_comm] at hi

theorem face_coset (hz : Z ⊆ S) (hr : R ⊆ S) : Coset S (face Z R) := by
  have hh := face_graph hz hr
  refine ⟨hh.sub,hh.full.nonempty,fun {A B C} ha hb hc => mem_face.mpr ?_⟩
  rw [mem_face] at ha hb hc
  intro i hi
  simp only [mem_symmDiff] at hi
  have h₀ := fun h => ha (mem_symmDiff.mpr h : i ∈ A ∆ Z)
  have h₁ := fun h => hb (mem_symmDiff.mpr h : i ∈ B ∆ Z)
  have h₂ := fun h => hc (mem_symmDiff.mpr h : i ∈ C ∆ Z)
  tauto

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
