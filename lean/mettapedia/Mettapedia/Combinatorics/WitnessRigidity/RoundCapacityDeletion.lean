import Mettapedia.Combinatorics.WitnessRigidity.RoundCapacityProtocols

/-!
# Adversarial erasures and monotone measurements

Any predicate on a finite set which is monotone under inclusion can
supply an answer bit. The computational cost of the predicate is free.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RoundCapacity
open Finset Priced Disclosure
open scoped Classical

variable {X Y V W I : Type*} {n m k : ℕ}

/-- One step can remove any item. -/
def deletion (W : Type*) : Balls (Finset W) where
  near s n d := d ⊆ s ∧ s.card ≤ d.card + n
  refl s _ := ⟨Subset.refl s, by omega⟩
  join := by
    rintro x y z a b c ⟨s, hx⟩ ⟨t, hy⟩ le
    exact ⟨t.trans s, by omega⟩

/-- After fewer than |a| deletions, every fixed output can be spoiled
with at most one more deletion. -/
theorem spoil (a z : Finset W) (i : ℕ) (lt : i < a.card)
    (hz : (deletion W).near a i z) (v : Option W) :
    ∃ y, (deletion W).near z 1 y ∧ ¬Correct y a v := by
  obtain ⟨sub, le⟩ := hz
  cases v with
  | none =>
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < z.card by omega)
    exact ⟨z, (deletion W).refl z 1, fun h => h ⟨w, hw, sub hw⟩⟩
  | some w =>
    refine ⟨z.erase w, ⟨erase_subset w z, ?_⟩, fun h => notMem_erase w z h.1⟩
    by_cases hw : w ∈ z
    · rw [card_erase_of_mem hw]; omega
    · rw [erase_eq_of_notMem hw]; omega

/-- No common witness on all small perturbations forces a long realized path. -/
theorem extraction {a t : Finset W} (sub : a ⊆ t) {p : Protocol (Finset W) (Option W)}
    (valid : p.Valid (deletion W)) (works : ∀ s ⊆ t, Correct s a (p.output s)) :
    ∃ z ⊆ a, a.card < capacity (p.path z) := by
  obtain ⟨z, hz, le⟩ := hard_path valid a a.card (fun s => Correct s a)
    (fun s hs => works s (hs.1.trans sub)) (spoil a)
  exact ⟨z, hz.1, le⟩

/-- The potential is the number of positive replies in this batch. -/
def positives (q : X → Fin m → Bool) (x : X) := univ.filter (q x · = true)

theorem falls_bits {B : Balls X} {q : X → Fin m → Bool}
    (mono : ∀ x y r, B.near x r y → ∀ i, q y i = true → q x i = true) :
    Falls B q (fun x => (positives q x).card) := by
  intro x y r hy ne
  apply card_lt_card
  have sub : positives q y ⊆ positives q x :=
    fun i hi => mem_filter.mpr ⟨mem_univ _, mono x y r hy i (mem_filter.mp hi).2⟩
  refine ⟨sub, fun rev => ne ?_⟩
  funext i
  rw [Bool.eq_iff_iff]
  simpa [positives] using
    (show i ∈ positives q y ↔ i ∈ positives q x from ⟨@sub i, @rev i⟩)

theorem positive_bound (q : X → Fin m → Bool) (x : X) : (positives q x).card ≤ m := by
  simpa using (card_le_univ (positives q x))

end Mettapedia.Combinatorics.WitnessRigidity.RoundCapacity
