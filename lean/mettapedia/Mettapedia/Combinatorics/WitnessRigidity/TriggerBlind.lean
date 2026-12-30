import Mettapedia.Combinatorics.WitnessRigidity.TriggerCylinders

/-!
# Settings without a singleton observation on the chosen coordinates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I} {P Q D : Finset I}


def silentSets (P : Finset I) (F : Finset (Finset I)) :=
  P.powerset.filter fun E => hits F E = ∅

def blind (P : Finset I) (F : Finset (Finset I)) :=
  ∑ E ∈ silentSets P F, (avoid F E).card

def defect (P : Finset I) (F : Finset (Finset I)) := 2^P.card - blind P F

omit [Fintype I] in
theorem blind_slice (ht : T ⊆ S) (F : Finset (Finset I)) :
    incoming S F T = blind (S \ T) (avoid F T) := by
  rw [incoming,sources ht,sum_image]
  · exact sum_congr rfl fun _ _ => congrArg card (avoid_union _ _ _)
  exact fun _ hu _ he => cancel_union
    (mem_powerset.mp (mem_filter.mp hu).1) (mem_powerset.mp (mem_filter.mp he).1)

omit [Fintype I] in
theorem blind_zero (S : Finset I) (F : Finset (Finset I)) : incoming S F ∅ = blind S F := by
  rw [blind_slice (empty_subset _),sdiff_empty]
  simp [avoid]

theorem blind_le (hf : F ⊆ S.powerset) : blind S F ≤ 2^S.card := by
  simpa only [blind_zero,sdiff_empty] using capacity_bound hf (empty_subset S)

theorem defect_add (hf : F ⊆ S.powerset) :
    defect S F + blind S F = 2^S.card := Nat.sub_add_cancel (blind_le hf)

theorem defect_zero (hf : F ⊆ S.powerset) :
    defect S F = 0 ↔ ∃ R ⊆ S, F = R.powerset := by
  have he := unused_iff hf (empty_subset S)
  rw [unused,blind_zero,sdiff_empty] at he
  simpa only [defect,show avoid F ∅ = F by simp [avoid]] using he

omit [Fintype I] in
theorem restricted_hits (he : E ⊆ P) (F : Finset (Finset I)) :
    hits (restrictTo P F) E = hits F E := by
  have hh (D : Finset I) : E ∩ (D ∩ P) = E ∩ D := by
    ext i
    simp only [mem_inter]
    grind
  ext i
  rw [hit,hit]
  constructor
  · rintro ⟨D,hd,hi⟩
    obtain ⟨R,hr,rfl⟩ := mem_image.mp hd
    exact ⟨_,hr,by rwa [hh] at hi⟩
  rintro ⟨D,hd,hi⟩
  exact ⟨_,mem_image_of_mem _ hd,(hh D).trans hi⟩

omit [Fintype I] in
theorem restricted_silent (P : Finset I) (F : Finset (Finset I)) :
    silentSets P (restrictTo P F) = silentSets P F :=
  filter_congr fun _ he => by rw [restricted_hits (mem_powerset.mp he)]

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
