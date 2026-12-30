import Mettapedia.Combinatorics.WitnessRigidity.TriggerStability

/-!
# Containment in an optimal cube below the first nonzero projected loss
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I} {P Q D : Finset I}


theorem projected_cube
    (ht : penalty S P F < 2^(S \ P).card) :
    ∃ R ⊆ P, restrictTo P F = R.powerset := by
  apply (defect_zero (restricted_in P F)).mp
  by_contra! h
  have he := Nat.mul_le_mul_left (2^(S \ P).card)
    (show 1 ≤ defect P (restrictTo P F) by omega)
  rw [Nat.mul_one] at he
  unfold penalty at ht
  omega

theorem near (hf : F ⊆ S.powerset) (h : P = prohibited S H)
    (hh : Antitone H) (he : H ∅)
    (ht : best S H - total S F H < 2^(S \ P).card) :
    ∃ U, Supports S H U ∧ F ⊆ U.powerset ∧
      (U.powerset \ F).card ≤ best S H - total S F H := by
  have hm := mixed hf h hh he
  have hp : P ⊆ S := h.symm ▸ prohibited_in _ _
  have hz : defect P (restrictTo P F) = 0 := by
    by_contra hne
    have hu := Nat.mul_le_mul_left (2^(S \ P).card)
      (show 1 ≤ defect P (restrictTo P F) by omega)
    rw [Nat.mul_one] at hu
    omega
  obtain ⟨R,hr,hr'⟩ := (defect_zero (restricted_in P F)).mp hz
  have hu := cylinder_covers hf P
  unfold holes at hm
  rw [hr',cylinder_cube hr hp] at hu hm
  exact ⟨_,allowed_in h hr,hu,by omega⟩

theorem trivial_stability (P : Finset I) : StabilityAt P (2^P.card) 1 := by
  intro G hg
  by_cases hz : defect P G = 0
  · obtain ⟨R,hr,rfl⟩ := (defect_zero hg).mp hz
    exact ⟨R,hr,by simp [distance]⟩
  refine ⟨P,Subset.refl _,?_⟩
  rw [one_mul,distance,sdiff_eq_empty_iff_subset.mpr hg,card_empty,zero_add]
  exact (card_le_card sdiff_subset).trans (by
    rw [card_powerset]
    exact Nat.le_mul_of_pos_right _ (by omega))

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
