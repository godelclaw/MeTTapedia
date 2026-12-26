import Mettapedia.Combinatorics.WitnessRigidity.PeelAlignment
import Mettapedia.Combinatorics.WitnessRigidity.PeelBatches
import Mettapedia.Combinatorics.WitnessRigidity.PetersenFull
import Mettapedia.Combinatorics.WitnessRigidity.SpokeFitCertificate

/-!
# The complete price spectrum of the Petersen spoke cut

There are plateaux at three and at five levels. The upper bound
for four levels covers three by monotonicity. From five on the
weighted rank certificate applies without any further computation.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PeelTable
open Priced Finset Petersen

variable {k r n : ℕ}

theorem blocks_more {W X : Type*} {R : W → X → Prop} {s : Finset W}
    (h : Blocks R s n k) (le : k ≤ r) : Blocks R s n r := by
  obtain ⟨t, sub, card, empty⟩ := blocks_peel_iff.mp h
  exact blocks_peel_iff.mpr ⟨t, sub, card, peel_later le empty⟩

theorem blocks_less {W X : Type*} {R : W → X → Prop} {s : Finset W}
    (h : Blocks R s n k) (le : r ≤ n) : Blocks R s r k := by
  obtain ⟨t, sub, card, empty⟩ := blocks_peel_iff.mp h
  obtain ⟨v, hv, size⟩ := exists_subset_card_eq (le.trans_eq card.symm)
  exact blocks_peel_iff.mpr ⟨v, hv.trans sub, size, subset_empty.mp
    ((peel_mono hv).trans empty.le)⟩

namespace Spokes

theorem certified {q : ℕ} (target : (k,q) ∈ targets) (pos : 0 < q)
    (h : Blocks edge univ n k) : n < q := by
  obtain ⟨s, _, card, empty⟩ := blocks_peel_iff.mp h
  rcases s.eq_empty_or_nonempty with e | e
  · simpa [e, ← card] using pos
  obtain ⟨t, eq, a, endAt⟩ := align e empty
  rw [← card, ← eq]
  exact aligned_bound a target endAt

def spectrum : ℕ → ℕ
  | 0 => 0
  | 1 => 12
  | 2 => 18
  | 3 => 20
  | 4 => 20
  | _+5 => 21

theorem upper (h : Blocks edge univ n k) : n ≤ spectrum k := by
  match k with
  | 0 =>
    obtain ⟨s, _, card, e⟩ := blocks_peel_iff.mp h
    change s = ∅ at e
    simp [← card, e, spectrum]
  | 1 => exact Nat.le_of_lt_succ (certified (q := 13) (by decide) (by decide) h)
  | 2 => exact Nat.le_of_lt_succ (certified (q := 19) (by decide) (by decide) h)
  | 3 => exact Nat.le_of_lt_succ (certified (k := 4) (q := 21) (by decide) (by decide)
      (blocks_more h (by decide)))
  | 4 => exact Nat.le_of_lt_succ (certified (q := 21) (by decide) (by decide) h)
  | _+5 => exact SpokeFit.triangular_bound h.triangular

theorem lower (k : ℕ) : Blocks edge univ (spectrum k) k := by
  match k with
  | 0 => exact blocks_peel_iff.mpr ⟨∅, empty_subset _, rfl, rfl⟩
  | 1 => exact lower12
  | 2 => exact lower18
  | 3 => exact lower20
  | 4 => exact four_levels
  | _+5 => exact blocks_more lower21 (by omega)

theorem spectrum_iff : Blocks edge univ n k ↔ n ≤ spectrum k :=
  ⟨upper, blocks_less (lower k)⟩

theorem full_spectrum : Blocks Proper univ n k ↔ n ≤ spectrum k :=
  full_blocks.symm.trans spectrum_iff

theorem free : freeWidth edge univ = 12 := by
  refine le_antisymm ?_ free12
  exact upper (k := 1) (one_block_iff.mpr (free_iff.mp le_rfl))

theorem optimum [NeZero k] :
    (∀ p : Side → Fin k, width Proper (fixed p) univ ≤ spectrum k) ∧
    ∃ p : Side → Fin k, width Proper (fixed p) univ = spectrum k := by
  have bound (p : Side → Fin k) : width Proper (fixed p) univ ≤ spectrum k :=
    full_spectrum.mp (blocks_iff.mpr ⟨p, le_rfl⟩)
  obtain ⟨p, hp⟩ := blocks_iff.mp (full_blocks.mp (lower k))
  exact ⟨bound, p, le_antisymm (bound p) hp⟩

theorem all_menus [NeZero k] (p : Side → Fin k) (s : Finset Side) :
    Small Proper (fixed p) s (spectrum k) := width_spec.mp (optimum.1 p) _ (subset_univ _)

theorem attained [NeZero k] :
    ∃ (p : Side → Fin k) (s : Finset Side), s.card = spectrum k ∧
      ∀ a ⊆ s, Covers Proper (fixed p) s a → a = s := by
  obtain ⟨p, ep⟩ := (optimum (k := k)).2
  obtain ⟨s, _, priv, size⟩ := width_attained Proper (fixed p) univ
  exact ⟨p, s, size.trans ep, fun _ sub cov => Subset.antisymm sub (priv.forced sub cov)⟩

end Spokes
end Mettapedia.Combinatorics.WitnessRigidity.PeelTable
