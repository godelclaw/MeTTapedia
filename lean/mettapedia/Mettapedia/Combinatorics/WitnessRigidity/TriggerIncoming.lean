import Mettapedia.Combinatorics.WitnessRigidity.TriggerTargets

/-!
# Exact capacity and equality on each target
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}


def silent (T : Finset I) := T = ∅

omit [Fintype I] in
theorem silent_anti : Antitone (silent (I := I)) := by
  intro T E h he
  exact subset_empty.mp ((show E = ∅ from he) ▸ h)

theorem silent_max (S : Finset I) : best S silent = 2^S.card := by
  rw [maximum_by_active]
  have he : S.powerset.filter silent = {∅} := by
    ext E
    simp [silent]
    grind
  rw [he,sum_singleton,sdiff_empty]

theorem sum_incoming (hf : F ⊆ S.powerset) (ht : T ⊆ S) :
    incoming S F T = total (S \ T) (avoid F T) silent := by
  rw [incoming,sources ht,by_active (avoid_in hf _)]
  rw [sum_image]
  · exact sum_congr (filter_congr fun _ _ => Iff.rfl) fun _ _ => congrArg card (avoid_union _ _ _)
  exact fun _ hu _ he => cancel_union
    (mem_powerset.mp (mem_filter.mp hu).1) (mem_powerset.mp (mem_filter.mp he).1)

theorem capacity_bound (hf : F ⊆ S.powerset) (ht : T ⊆ S) :
    incoming S F T ≤ 2^(S \ T).card := by
  rw [sum_incoming hf ht,← silent_max]
  exact total_le _ _ silent_anti

theorem saturated (hf : F ⊆ S.powerset) (ht : T ⊆ S) :
    incoming S F T = 2^(S \ T).card ↔
      ∃ R ⊆ S \ T, avoid F T = R.powerset := by
  rw [sum_incoming hf ht,← silent_max,← full,
    equality (avoid_in hf _) silent_anti (show silent ∅ from rfl)]
  simp [silent]

def unused (S : Finset I) (F : Finset (Finset I)) (T : Finset I) :=
  2^(S \ T).card - incoming S F T

theorem unused_add (hf : F ⊆ S.powerset) (ht : T ⊆ S) :
    unused S F T + incoming S F T = 2^(S \ T).card :=
  Nat.sub_add_cancel (capacity_bound hf ht)

theorem unused_iff (hf : F ⊆ S.powerset) (ht : T ⊆ S) :
    unused S F T = 0 ↔ ∃ R ⊆ S \ T, avoid F T = R.powerset := by
  rw [← saturated hf ht]
  have := unused_add hf ht
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
