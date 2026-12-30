import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Finset.SymmDiff
import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveHereditary

/-!
# Changing the reference and the metric on families of binary words
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

open scoped symmDiff
variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}

variable {J K : Finset I}

variable {Z U V W : Finset I}


def shift (Z : Finset I) (F : Finset (Finset I)) := F.image (· ∆ Z)
def face (Z R : Finset I) := shift Z R.powerset

theorem mem_shift : D ∈ shift Z F ↔ D ∆ Z ∈ F := by
  rw [shift,mem_image]
  constructor
  · rintro ⟨Y,hy,rfl⟩
    rwa [symmDiff_symmDiff_cancel_right]
  exact fun h => ⟨_,h,symmDiff_symmDiff_cancel_right _ _⟩

theorem shift_twice (Z : Finset I) (F : Finset (Finset I)) : shift Z (shift Z F) = F := by
  ext
  rw [mem_shift,mem_shift,symmDiff_symmDiff_cancel_right]

theorem shift_zero (F : Finset (Finset I)) : shift ∅ F = F := by
  ext E
  rw [mem_shift,show E ∆ ∅ = E by ext; simp [mem_symmDiff]]

theorem shift_size (Z : Finset I) (F : Finset (Finset I)) : (shift Z F).card = F.card :=
  card_image_of_injective F (symmDiff_left_injective _)

theorem shift_sub (hf : F ⊆ S.powerset) (hz : Z ⊆ S) : shift Z F ⊆ S.powerset := by
  intro D hd
  obtain ⟨E,he,rfl⟩ := mem_image.mp hd
  exact mem_powerset.mpr (symmDiff_subset_union.trans
    (union_subset (mem_powerset.mp (hf he)) hz))

theorem shift_diff (Z : Finset I) (F G : Finset (Finset I)) :
    shift Z F \ shift Z G = shift Z (F \ G) := by
  ext
  rw [mem_sdiff,mem_shift,mem_shift,mem_shift,mem_sdiff]

theorem isometry (Z : Finset I) (F G : Finset (Finset I)) :
    distance (shift Z F) (shift Z G) = distance F G := by
  rw [distance,shift_diff,shift_diff,shift_size,shift_size,distance]

theorem shift_distance (Z R : Finset I) (F : Finset (Finset I)) :
    distance F (face Z R) = distance (shift Z F) R.powerset := by
  rw [face,← isometry Z F,shift_twice]

theorem shifted_equality (hf : F ⊆ S.powerset) (hz : Z ⊆ S) :
    excess S (shift Z F) = 0 ↔ ∃ R ⊆ S, F = face Z R := by
  have hh := shift_sub hf hz
  have he : excess S (shift Z F) = 0 ↔
      (peelable S (shift Z F)).card = (shift Z F).card := by
    have := peel_bound hh
    unfold excess
    omega
  rw [he,peel_exact hh]
  constructor
  · rintro ⟨R,hr,he⟩
    exact ⟨R,hr,(shift_twice Z F).symm.trans (congrArg (shift Z) he)⟩
  rintro ⟨R,hr,rfl⟩
  exact ⟨R,hr,shift_twice _ _⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
