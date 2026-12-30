import Mettapedia.Combinatorics.WitnessRigidity.TriggerHoles

/-!
# A relative interior estimate at every target simultaneously
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I} {P Q D : Finset I}


def blocked (S : Finset I) (V : Finset (Finset I)) (T : Finset I) :=
  ceiling S V T \ T

def penalty (S P : Finset I) (F : Finset (Finset I)) :=
  2^(S \ P).card * defect P (restrictTo P F) + missingMass S P F

theorem penalty_add (hf : F ⊆ S.powerset) (hp : P ⊆ S) :
    penalty S P F + blind P F = 2^S.card := by
  rw [penalty,add_assoc,add_comm (missingMass _ _ _),hole_balance hf hp,
    ← Nat.mul_add,defect_add (restricted_in _ _),← pow_add,card_sdiff_add_card_eq_card hp]

omit [Fintype I] in
theorem blocked_in (S : Finset I) (V : Finset (Finset I)) (T : Finset I) :
    blocked S V T ⊆ S \ T :=
  sdiff_subset_sdiff (ceiling_sub _ _ _) (Subset.refl _)

omit [Fintype I] in
theorem mem_blocked : i ∈ blocked S V T ↔ i ∈ S ∧ i ∉ T ∧ insert i T ∉ V := by
  rw [blocked,mem_sdiff,mem_ceiling]
  tauto

theorem charge_eq (hf : F ⊆ S.powerset) (ht : T ⊆ S) (V : Finset (Finset I)) :
    charge S F V T = penalty (S \ T) (blocked S V T) (avoid F T) := by
  rw [charge,blind_slice (under_ceiling ht V)]
  have he := penalty_add (avoid_in hf T) (blocked_in S V T)
  unfold blocked at he ⊢
  omega

theorem relative_loss (hf : F ⊆ S.powerset) (hv : V ⊆ S.powerset) :
    (∑ T ∈ V, penalty (S \ T) (blocked S V T) (avoid F T)) ≤ shortfall S F V := by
  refine le_trans ?_ (charges hf hv)
  exact sum_le_sum fun _ ht => (charge_eq hf (mem_powerset.mp (hv ht)) _).ge

theorem projection_loss (hf : F ⊆ S.powerset) (hv : V ⊆ S.powerset) (he : ∅ ∈ V)
    (hp : P = S.filter fun i => {i} ∉ V) :
    2^(S \ P).card * defect P (restrictTo P F) + (holes S P F).card ≤ shortfall S F V := by
  have hb : blocked S V ∅ = P := by
    ext i
    simp [hp,mem_blocked]
  have h := charge_le hf hv he
  rw [charge_eq hf (empty_subset _) _,hb,sdiff_empty,show avoid F ∅ = F by simp [avoid],
    penalty] at h
  exact le_trans (Nat.add_le_add_left (holes_le _ _ _) _) h

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
