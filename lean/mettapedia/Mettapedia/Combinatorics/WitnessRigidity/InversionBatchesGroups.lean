import Mettapedia.Combinatorics.WitnessRigidity.InversionBatchesLower

/-!
# A monotone priority index for a batch

Encode the highest priority group having a live candidate. The same
remaining schedule suffices for every reply, including the default
group where a hit need not exist.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.InversionBatches
open Finset Priced RoundCapacity CoverChoice
open scoped Classical

variable {X Y W V : Type*} {n m k g : ℕ} {R : X → X → Prop}

variable {d : Finset W}

def Route (d : Finset W) (fallback : Option W) (n k : ℕ) :=
  ∃ (q : Finset W → Fin n) (next : Fin n → Finset W × Option W),
    Monotone q ∧
    (∀ i, (next i).1 ⊆ d ∧ (next i).1.card < k) ∧
    ∀ s out, Returns s (next (q s)).1 (next (q s)).2 out → Returns s d fallback out

theorem groups (pos : 0 < k) (fallback : Option W) (bound : d.card < n*k) :
    Route d fallback n k := by
  induction n generalizing d with
  | zero => simp at bound
  | succ n ih =>
    by_cases small : d.card < k
    · exact ⟨fun _ => 0, fun _ => (d, fallback), monotone_const,
        fun _ => ⟨Subset.refl _, small⟩, fun _ _ h => h⟩
    obtain ⟨b, sub, card⟩ := exists_subset_card_eq (le_of_not_gt small)
    obtain ⟨w, hw⟩ := card_pos.mp (card.symm ▸ pos : 0 < b.card)
    obtain ⟨q, next, mono, size, ok⟩ := ih (d := d \ b)
      (by rw [card_sdiff_of_subset sub, card]; rw [Nat.succ_mul] at bound; omega)
    let step (s : Finset W) := if Hit s b then Fin.last n else (q s).castSucc
    let out : Fin (n+1) → Finset W × Option W :=
      Fin.lastCases (motive := fun _ => Finset W × Option W) (b.erase w, some w) next
    refine ⟨step, out, ?_, ?_, ?_⟩
    · intro s t le
      unfold step
      split
      · rename_i hit
        obtain ⟨v, hv, vb⟩ := hit
        rw [ite_eq_left (show Hit t b from ⟨v, le hv, vb⟩)]
      split
      · exact Fin.le_last _
      · exact Fin.castSucc_le_castSucc_iff.mpr (mono le)
    · intro i
      induction i using Fin.lastCases with
      | last =>
        simp only [out, Fin.lastCases_last]
        exact ⟨(erase_subset _ _).trans sub, by rw [card_erase_of_mem hw, card]; omega⟩
      | cast i =>
        simp only [out, Fin.lastCases_castSucc]
        exact ⟨(size i).1.trans sdiff_subset, (size i).2⟩
    · intro s v h
      by_cases hit : Hit s b
      · simp only [step, ite_eq_left hit, out, Fin.lastCases_last] at h
        exact positive_block sub hw hit h
      · simp only [step, ite_eq_right hit, out, Fin.lastCases_castSucc] at h
        exact negative_block hit (ok s v h)

end Mettapedia.Combinatorics.WitnessRigidity.InversionBatches
