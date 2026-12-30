import Mettapedia.Combinatorics.WitnessRigidity.TriggerIncoming

/-!
# A conservation law for arbitrary weights on the target sets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}


def targets (U : Finset (Finset I)) (F : Finset (Finset I)) (E : Finset I) :=
  U.filter (CanSend F E)

variable {M : Type} [AddCommMonoid M] {V : Finset (Finset I)}

omit [Fintype I] in
theorem target_sum (S : Finset I) (F V : Finset (Finset I)) (w : Finset I → M) :
    (∑ T ∈ V, incoming S F T • w T) =
      ∑ E ∈ S.powerset, (avoid F E).card • ∑ T ∈ targets V F E, w T := by
  simp only [incoming,targets,sum_smul,smul_sum,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun E _ => sum_congr rfl fun T _ => ?_
  by_cases h : CanSend F E T <;> simp [h]

/-- Every load is charged on its entire interval of possible destinations. -/
theorem balance (hf : F ⊆ S.powerset) (hv : V ⊆ S.powerset) (w : Finset I → M) :
    (∑ T ∈ V, unused S F T • w T) +
      (∑ E ∈ S.powerset, (avoid F E).card • ∑ T ∈ targets V F E, w T) =
      ∑ T ∈ V, (2^(S \ T).card : ℕ) • w T := by
  rw [← target_sum,← sum_add_distrib]
  exact sum_congr rfl fun T ht => by rw [← add_smul,unused_add hf (mem_powerset.mp (hv ht))]

theorem balance_card (hf : F ⊆ S.powerset) (hv : V ⊆ S.powerset) :
    (∑ T ∈ V, unused S F T) +
      (∑ E ∈ S.powerset, (avoid F E).card * (targets V F E).card) =
      ∑ T ∈ V, 2^(S \ T).card := by
  simpa only [smul_eq_mul,mul_one,sum_const] using balance hf hv (fun _ => 1 : Finset I → ℕ)

omit [Fintype I] in
theorem mem_targets :
    T ∈ targets V F E ↔ T ∈ V ∧ hits F E ⊆ T ∧ T ⊆ E := mem_filter

omit [Fintype I] in
theorem positive_target (hh : Antitone H) (he : E ⊆ S) :
    0 < (targets (S.powerset.filter H) F E).card ↔ H (hits F E) := by
  rw [card_pos]
  constructor
  · rintro ⟨T,ht⟩
    obtain ⟨hm,hs,_⟩ := mem_targets.mp ht
    exact hh hs (mem_filter.mp hm).2
  intro h
  exact ⟨_,mem_targets.mpr ⟨mem_filter.mpr
    ⟨mem_powerset.mpr ((hits_sub _ _).trans he),h⟩,Subset.refl _,hits_sub _ _⟩⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
