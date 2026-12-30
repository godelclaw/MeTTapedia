import Mettapedia.Combinatorics.WitnessRigidity.TriggerBalance

/-!
# Exact loss including all multiple destinations for arbitrary tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}


variable {V : Finset (Finset I)}

/-- A setting qualifies when some target between its hits and its active set belongs to V. -/
def possible (S : Finset I) (F V : Finset (Finset I)) :=
  ∑ E ∈ S.powerset.filter (fun E => 0 < (targets V F E).card), (avoid F E).card

def space (S : Finset I) (V : Finset (Finset I)) : ℕ := ∑ T ∈ V, 2^(S \ T).card

def extra (F V : Finset (Finset I)) (E : Finset I) :=
  (avoid F E).card * ((targets V F E).card - 1)

theorem contributions (hf : F ⊆ S.powerset) (hv : V ⊆ S.powerset) :
    (∑ T ∈ V, unused S F T) + (∑ E ∈ S.powerset, extra F V E) +
      possible S F V = space S V := by
  rw [space,← balance_card hf hv,possible,sum_filter,add_assoc,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun E _ => ?_
  unfold extra
  cases (targets V F E).card <;> simp [Nat.mul_succ]

theorem interval_bound (hf : F ⊆ S.powerset) (hv : V ⊆ S.powerset) :
    possible S F V ≤ space S V := by
  have := contributions hf hv
  omega

theorem interval_eq (hf : F ⊆ S.powerset) (hv : V ⊆ S.powerset) :
    possible S F V = space S V ↔
      (∀ T ∈ V, ∃ R ⊆ S \ T, avoid F T = R.powerset) ∧
      ∀ E ⊆ S, (avoid F E).Nonempty → (targets V F E).card ≤ 1 := by
  rw [← contributions hf hv,eq_comm,add_eq_right,Nat.add_eq_zero_iff,
    sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),
    sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  refine and_congr (forall_congr' fun T => forall_congr' fun ht =>
    unused_iff hf (mem_powerset.mp (hv ht))) ?_
  apply forall_congr'
  intro E
  rw [mem_powerset]
  apply forall_congr'
  intro _
  rw [extra,Nat.mul_eq_zero,Nat.sub_eq_zero_iff_le,← card_pos]
  omega

theorem possible_eq (hf : F ⊆ S.powerset) (hh : Antitone H) :
    possible S F (S.powerset.filter H) = total S F H := by
  rw [possible,by_active hf]
  exact sum_congr (filter_congr fun _ he => positive_target hh (mem_powerset.mp he))
    fun _ _ => rfl

theorem split_loss (hf : F ⊆ S.powerset) (hh : Antitone H) :
    best S H - total S F H = (∑ T ∈ S.powerset.filter H, unused S F T) +
      ∑ E ∈ S.powerset, extra F (S.powerset.filter H) E := by
  rw [← possible_eq hf hh,maximum_by_active,← space,← contributions hf (filter_subset _ _)]
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
