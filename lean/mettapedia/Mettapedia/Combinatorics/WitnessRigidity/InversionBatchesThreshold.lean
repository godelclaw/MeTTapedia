import Mettapedia.Combinatorics.WitnessRigidity.InversionBatchesExact
import Mathlib.Data.Nat.Choose.Sum

/-!
# Price thresholds and saturation of a batch

When the number of phases reaches the largest Boolean layer, a batch
can convey all of its bit patterns even on a chain.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.InversionBatches
open Finset Priced RoundCapacity CoverChoice
open scoped Classical

variable {X Y W V : Type*} {n m k g : ℕ} {R : X → X → Prop}

open SymmetricChains

theorem no_negations (m : ℕ) : (Batch.mk m 0).size = m+1 := by
  unfold Batch.size volume
  simp only [pow_zero]
  calc
    _ = ∑ _ ∈ range (m+1), 1 := by
      apply sum_congr rfl
      intro i hi
      exact min_eq_left (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hi)))
    _ = m+1 := by simp

theorem Batch.ceiling (b : Batch) : b.size ≤ 2 ^ b.bits := by
  unfold Batch.size volume
  rw [← Nat.sum_range_choose b.bits]
  exact sum_le_sum (fun _ _ => min_le_right _ _)

theorem Batch.saturated (b : Batch) :
    b.size = 2 ^ b.bits ↔ b.bits.choose (b.bits/2) ≤ 2 ^ b.gates := by
  unfold Batch.size volume
  rw [← Nat.sum_range_choose b.bits]
  constructor
  · intro eq
    by_contra! h
    have lt : (∑ i ∈ range (b.bits + 1), min (2^b.gates) (b.bits.choose i)) <
        ∑ i ∈ range (b.bits+1), b.bits.choose i := by
      apply sum_lt_sum (fun i _ => min_le_right _ _)
      exact ⟨b.bits/2, mem_range.mpr (by omega), (min_le_left _ _).trans_lt h⟩
    exact lt.ne eq
  · intro h
    exact sum_congr rfl fun i _ => min_eq_right ((Nat.choose_le_middle _ _).trans h)

theorem Batch.basic_bound (b : Batch) : b.size ≤ (b.bits+1)*2^b.gates := by
  unfold Batch.size volume
  calc
    _ ≤ ∑ _ ∈ range (b.bits+1), 2^b.gates := sum_le_sum (fun _ _ => min_le_left _ _)
    _ = _ := by simp

variable {P : Type*} [Preorder P] {A : W → X → Prop} {p : W → X → P} {s : Finset W}

theorem price_iff (cost : List Batch → Prop) :
    Selects (affordable A p) s Set.Finite cost ↔
      ∃ b, cost b ∧ Small A p s (budget b - 1) := by
  rw [finite_iff (fun _ h => h)]
  refine exists_congr fun b => and_congr_right fun _ => ?_
  have := budget_pos b
  constructor
  · rintro ⟨t, ht, rep, bound⟩
    exact ⟨t, ht, by omega, CoverChoice.represents_iff.mp rep⟩
  rintro ⟨t, ht, bound, rep⟩
  exact ⟨t, ht, CoverChoice.represents_iff.mpr rep, by omega⟩

theorem uniform_iff (A : W → X → Prop) (p : W → X → P) (t : Finset W)
    (cost : List Batch → Prop) :
    (∀ s ⊆ t, Selects (affordable A p) s Set.Finite cost) ↔
      ∃ b, cost b ∧ width A p t < budget b := by
  constructor
  · intro h
    obtain ⟨s, sub, priv, size⟩ := width_attained A p t
    obtain ⟨b, hb, d, hd, bound, rep⟩ := (price_iff cost).mp (h s sub)
    have le := card_le_card (priv.forced hd rep)
    have := budget_pos b
    exact ⟨b, hb, by omega⟩
  rintro ⟨b, hb, ok⟩ s sub
  have := budget_pos b
  exact (price_iff cost).mpr ⟨b, hb, width_spec.mp (by omega) s sub⟩

theorem three_bits :
    (Batch.mk 3 0).size = 4 ∧ (Batch.mk 3 1).size = 6 ∧ (Batch.mk 3 2).size = 8 :=
  by decide

theorem two_batches :
    budget [⟨2,0⟩, ⟨2,1⟩] = 12 ∧ budget [⟨2,1⟩, ⟨2,0⟩] = 12 := by decide

end Mettapedia.Combinatorics.WitnessRigidity.InversionBatches
