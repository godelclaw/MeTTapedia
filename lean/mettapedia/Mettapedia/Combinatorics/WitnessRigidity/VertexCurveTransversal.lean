import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveRank

/-!
# Best approximation by one word per trace on specified coordinates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

open scoped symmDiff
variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}

variable {J K : Finset I}

variable {Z U V W : Finset I}


structure Transversal (S R : Finset I) (G : Finset (Finset I)) : Prop where
  sites : R ⊆ S
  sub : G ⊆ S.powerset
  full : G.Shatters R
  size : G.card = 2^R.card

theorem trace_full : G.Shatters R ↔ restrictTo R G = R.powerset := by
  rw [shatters_iff,restrictTo]
  simp_rw [inter_comm R]

theorem Transversal.inj (h : Transversal S R G) :
    Set.InjOn (fun D => D ∩ R) (G : Set (Finset I)) := by
  apply card_image_iff.mp
  rw [← restrictTo,trace_full.mp h.full,card_powerset,h.size]

theorem Transversal.overlap (h : Transversal S R G) (F : Finset (Finset I)) :
    (F ∩ G).card ≤ (restrictTo R F).card := by
  refine card_le_card_of_injOn (· ∩ R) (fun _ hd => mem_image_of_mem _ (mem_inter.mp hd).1) ?_
  exact h.inj.mono (show (↑(F ∩ G) : Set (Finset I)) ⊆ G from fun _ hd => (mem_inter.mp hd).2)

theorem overlap_cost (F G : Finset (Finset I)) :
    distance F G + 2 * (F ∩ G).card = F.card + G.card := by
  have hh := difference F G
  have ha := card_sdiff_add_card_inter G F
  rw [inter_comm] at ha
  omega

theorem Transversal.price (h : Transversal S R G) (F : Finset (Finset I)) :
    F.card + 2^R.card ≤ distance F G + 2 * (restrictTo R F).card := by
  rw [← h.size,← overlap_cost]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (h.overlap F)) _

theorem Transversal.tight (h : Transversal S R G) (F : Finset (Finset I)) :
    F.card + 2^R.card = distance F G + 2 * (restrictTo R F).card ↔
      restrictTo R F = restrictTo R (F ∩ G) := by
  have hs : restrictTo R (F ∩ G) ⊆ restrictTo R F := image_mono _ inter_subset_left
  have hc : (restrictTo R (F ∩ G)).card = (F ∩ G).card :=
    card_image_iff.mpr (h.inj.mono (fun _ hd => (mem_inter.mp hd).2))
  rw [← h.size,← overlap_cost,← hc]
  exact ⟨fun he => (eq_of_subset_of_card_le hs (by omega)).symm,fun he =>
    by rw [he]⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
