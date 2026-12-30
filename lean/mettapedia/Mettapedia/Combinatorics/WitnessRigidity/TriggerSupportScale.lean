import Mettapedia.Combinatorics.WitnessRigidity.TriggerSupport

/-!
# Scaling under unused coordinates and the exact top equality case
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I} {P Q D : Finset I} {A B C J X Y : Finset I}


theorem supported_on (hf : F ⊆ R.powerset) (hr : R ⊆ S) : F ⊆ S.powerset :=
  fun _ hd => mem_powerset.mpr ((mem_powerset.mp (hf hd)).trans hr)

theorem blind_scale (hf : F ⊆ R.powerset) (hr : R ⊆ S) :
    blind S F = 2^(S \ R).card * blind R F := by
  have hh (J) (hj : J ∈ stableSets S F) : J ∩ R ∈ stableSets R F :=
    mem_stable.mpr ⟨inter_subset_right,(fixed_restrict hf).mp (mem_stable.mp hj).2⟩
  rw [blind_count (supported_on hf hr),blind_count hf,
    ← sum_fiberwise_of_maps_to (g := fun J => J ∩ R) hh,mul_sum]
  refine sum_congr rfl fun J hj => ?_
  have he : (stableSets S F).filter (fun K => K ∩ R = J) = cylinder S R {J} := by
    ext K
    rw [mem_filter,mem_stable,mem_cylinder,mem_singleton]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(fixed_restrict hf).mpr
      (h.2.symm ▸ (mem_stable.mp hj).2)⟩,h.2⟩⟩
  have hcard := cylinder_size hr (singleton_subset_iff.mpr (mem_powerset.mpr
    (mem_stable.mp hj).1))
  rw [card_singleton,mul_one] at hcard
  rw [sum_congr rfl (fun K hk => congrArg card ((induce_restrict hf K).trans
    (congrArg (induces F) (mem_filter.mp hk).2))),sum_const,he,hcard,smul_eq_mul]

theorem defect_scale (hf : F ⊆ R.powerset) (hr : R ⊆ S) :
    defect S F = 2^(S \ R).card * defect R F := by
  rw [defect,blind_scale hf hr,defect,Nat.mul_sub,← pow_add,
    card_sdiff_add_card_eq_card hr]

theorem peel_exact (hf : F ⊆ S.powerset) :
    (peelable S F).card = F.card ↔ ∃ R ⊆ S, F = R.powerset := by
  constructor
  · rw [peel_on_support hf]
    exact fun h => ⟨_,footprint_in hf,peel_full (in_footprint _) (uses_footprint _) h⟩
  rintro ⟨R,hr,rfl⟩
  refine le_antisymm (card_le_card ?_) (peel_bound hf)
  rw [peel_on_support hf]
  exact supported_on (inside_in _ _) (footprint_in (Subset.refl _))

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
