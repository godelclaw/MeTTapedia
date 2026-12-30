import Mettapedia.Combinatorics.WitnessRigidity.TriggerBlind

/-!
# Exact score lost to incomplete fibers of a coordinate projection
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I} {P Q D : Finset I}


def holes (S P : Finset I) (F : Finset (Finset I)) :=
  cylinder S P (restrictTo P F) \ F

def missingMass (S P : Finset I) (F : Finset (Finset I)) :=
  ∑ E ∈ silentSets P F, (avoid (holes S P F) E).card

theorem hole_count (hf : F ⊆ S.powerset) (hp : P ⊆ S) :
    (holes S P F).card = 2^(S \ P).card * (restrictTo P F).card - F.card := by
  rw [holes,card_sdiff_of_subset (cylinder_covers hf _),cylinder_size hp (restricted_in _ _)]

theorem avoid_cylinder (he : E ⊆ P) (S : Finset I) (G : Finset (Finset I)) :
    avoid (cylinder S P G) E = cylinder S P (avoid G E) := by
  ext D
  simp only [mem_avoid,mem_cylinder,disjoint_left]
  grind

theorem avoid_diff (hf : F ⊆ G) (E : Finset I) :
    (avoid F E).card + (avoid (G \ F) E).card = (avoid G E).card := by
  have he : avoid (G \ F) E = avoid G E \ avoid F E := by
    ext D
    simp only [mem_avoid,mem_sdiff]
    tauto
  rw [he,add_comm]
  exact card_sdiff_add_card_eq_card (filter_subset_filter _ hf)

theorem hole_balance (hf : F ⊆ S.powerset) (hp : P ⊆ S) :
    blind P F + missingMass S P F = 2^(S \ P).card * blind P (restrictTo P F) := by
  rw [blind,missingMass,← sum_add_distrib,blind,restricted_silent,mul_sum]
  refine sum_congr rfl fun E he => ?_
  have h := mem_powerset.mp (mem_filter.mp he).1
  rw [holes,avoid_diff (cylinder_covers hf _),avoid_cylinder h]
  exact cylinder_size hp ((filter_subset _ _).trans (restricted_in _ _))

theorem holes_le (S P : Finset I) (F : Finset (Finset I)) :
    (holes S P F).card ≤ missingMass S P F := by
  have hh : ∅ ∈ silentSets P F := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    subset_empty.mp (hits_sub _ _)⟩
  have he := single_le_sum (f := fun E => (avoid (holes S P F) E).card)
    (fun _ _ => Nat.zero_le _) hh
  simpa only [missingMass,show avoid (holes S P F) ∅ = holes S P F by simp [avoid]] using he

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
