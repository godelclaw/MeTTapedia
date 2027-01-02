module

public import Mettapedia.GSLT.Coordination.RepeatingJoin
public import Mathlib.Data.Finset.Card

/-!
# When the number of waiting lines stops being enough

For one repeating join, take a fixed item and source and let every line have
an occurrence identity. Compare snapshots **before any consumption**. They
may overlap arbitrarily. Two snapshots of a side with one line each can mean
one or two lines in all. Even an exact count in each copy cannot decide how
many reports to issue when enough partners arrive.

With arbitrary future overlaps a sufficient summary has to distinguish the
whole set of identities. With a known overlap size, counts do suffice for a
single merge. This is separate from effects that copies have already emitted.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Coordination.RejoiningOccurrences

open Mettapedia.GSLT.RepeatingJoin

variable {Id : Type}

/-- Supply enough distinct partners on the other side. The observer only
counts firings, without looking at the stored lines or their identities. -/
def reports (left : Finset Id) (partners : Nat) : Nat :=
  fired (fun _ _ => 0)
    (List.replicate left.card ((),false) ++ List.replicate partners ((),true)) ()

theorem reports_eq (left : Finset Id) (n : Nat) : reports left n = min left.card n := by
  have settled : Settled (fun (_ : Unit) (_ : Bool) => 0) := fun _ h => h true rfl
  unfold reports
  rw [fired_eq_inf' settled]
  apply le_antisymm
  · apply le_min
    · exact (Finset.inf'_le _ (Finset.mem_univ false)).trans (by simp [List.count_replicate])
    · exact (Finset.inf'_le _ (Finset.mem_univ true)).trans (by simp [List.count_replicate])
  · apply Finset.le_inf'
    intro b _
    cases b <;> simp [List.count_replicate]

variable [DecidableEq Id]

theorem shared_or_distinct (a b : Id) (different : a ≠ b) :
    reports ({a} ∪ {a} : Finset Id) 2 = 1 ∧ reports ({a} ∪ {b} : Finset Id) 2 = 2 := by
  simp [reports_eq, different]

theorem no_counts_only (a b : Id) (different : a ≠ b) :
    ¬ ∃ combine : Nat → Nat → Nat, ∀ x y : Finset Id, combine x.card y.card = reports (x ∪ y) 2 := by
  rintro ⟨combine, h⟩
  obtain ⟨same, apart⟩ := shared_or_distinct a b different
  have u := (h {a} {a}).trans same
  have v := (h {a} {b}).trans apart
  rw [Finset.card_singleton, Finset.card_singleton] at v
  rw [Finset.card_singleton] at u
  exact (by decide : (1 : Nat) ≠ 2) (u.symm.trans v)

/-- Overlap is sufficient for a single merge. Knowing the common ancestor
works only if its lines are exactly the overlap. -/
theorem with_overlap (x y : Finset Id) (n : Nat) :
    reports (x ∪ y) n = min (x.card + y.card - (x ∩ y).card) n := by
  rw [reports_eq, ← Finset.card_union_add_card_inter, Nat.add_sub_cancel]

/-- No lossless compression can identify distinct sets when an arbitrary
overlapping copy can reappear. The continuation needs only one other line
and a sufficient supply of partners. -/
theorem all_overlaps_iff (x y : Finset Id) :
    (∀ z : Finset Id, z.card ≤ 1 → ∀ n, reports (x ∪ z) n = reports (y ∪ z) n) ↔ x = y := by
  refine ⟨fun h => ?_, by rintro rfl; simp⟩
  have count (z : Finset Id) (hz : z.card ≤ 1) : (x ∪ z).card = (y ∪ z).card := by
    have e := h z hz ((x ∪ z).card + (y ∪ z).card)
    simpa [reports_eq] using e
  have size : x.card = y.card := by simpa using count ∅ (by simp)
  ext a
  have eq := count {a} (by simp)
  by_cases hx : a ∈ x <;> by_cases hy : a ∈ y <;>
    simp [Finset.union_comm _ ({a} : Finset Id), hx, hy, size] at eq ⊢

theorem summary_iff {M : Type} (save : Finset Id → M) :
    (∀ x y, save x = save y → ∀ z n, reports (x ∪ z) n = reports (y ∪ z) n) ↔
      Function.Injective save := by
  exact ⟨fun h x y same => (all_overlaps_iff x y).mp fun z _ => h x y same z,
    fun h _ _ same _ _ => by rw [h same]⟩

end Mettapedia.GSLT.Coordination.RejoiningOccurrences
