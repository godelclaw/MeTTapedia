import Mettapedia.Combinatorics.WitnessRigidity.ReplicationAlias

/-!
# Retest profiles compose under observation and concatenation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Replication
open Finset CrossRead CrossMass SkipTrace SkipProgram ProbeProjection
open scoped Classical

noncomputable section

variable {I J K : Type*} {p : Wiring I J} {q : Wiring J K}
variable {h l : List I} {i : I} {j : J}

theorem reused_sub (l : List I) : reused l ⊆ l.toFinset :=
  filter_subset _ _

theorem reused_nodup (h : l.Nodup) : reused l = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  exact (not_le_of_gt (Nat.lt_succ_of_le (List.nodup_iff_count_le_one.mp h i)))
    (mem_reused.mp hi)

theorem support_empty (p : Wiring I J) : p.support ∅ = ∅ := by
  ext i
  simp [Wiring.mem_support]

theorem aliases_list (p : Wiring I J) (u : Finset J) :
    reused (p.trace u.toList) = aliases p u := by
  rw [reused_trace,reused_nodup (nodup_toList _),support_empty,empty_union,toList_toFinset]

theorem aliases_comp (p : Wiring I J) (q : Wiring J K) (u : Finset K) :
    aliases (p.comp q) u = p.support (aliases q u) ∪ aliases p (q.support u) := by
  rw [← aliases_list,Wiring.trace_comp,reused_trace,aliases_list,← Wiring.support_trace,
    toList_toFinset]

theorem support_sub (p : Wiring I J) {u v : Finset J} (hu : u ⊆ v) :
    p.support u ⊆ p.support v := by
  intro i hi
  obtain ⟨j,hj,h⟩ := (p.mem_support u i).mp hi
  exact (p.mem_support v i).mpr ⟨j,hu hj,h⟩

theorem support_card (p : Wiring I J) (u : Finset J) : (p.support u).card ≤ u.card := by
  have he := p.account u
  have hh : (p.active u).card ≤ u.card := card_filter_le _ _
  omega

theorem optimal (p : Wiring I J) (u : Finset J) (r : ℕ) :
    (∀ l : List J, l.toFinset ⊆ u →
      (reused (p.trace l)).card ≤ (reused l).card + r) ↔ (aliases p u).card ≤ r := by
  constructor
  · intro ht
    simpa only [aliases_list,reused_nodup (nodup_toList _),card_empty,zero_add] using
      ht u.toList (by simp)
  · intro hr l hl
    rw [reused_trace]
    exact (card_union_le _ _).trans (Nat.add_le_add (support_card _ _)
      ((card_le_card (aliases_mono p hl)).trans hr))

end

end Mettapedia.Combinatorics.WitnessRigidity.Replication
