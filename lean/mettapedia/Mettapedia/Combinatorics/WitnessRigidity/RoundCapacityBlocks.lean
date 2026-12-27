import Mettapedia.Combinatorics.WitnessRigidity.RoundCapacityBatches

/-!
# Fixed batches of hit tests attain the product bound

A positive group of size c can be handled by the same continuation
schedule as c - 1 unknown points with no promise. Keep one point in
reserve, to return if the rest are absent.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RoundCapacity
open Finset Priced Disclosure
open scoped Classical

variable {X Y V W I : Type*} {n m k : ℕ}

variable {A : I → Finset W} {a s d b : Finset W} {w : W}
  {fallback out : Option W} {tail : List ℕ}

theorem positive_block (sub : b ⊆ d) (hw : w ∈ b) (hit : Hit s b)
    (h : Returns s (b.erase w) (some w) out) : Returns s d fallback out := by
  left
  rcases h with ⟨v, hv, he, eq⟩ | ⟨miss, eq⟩
  · exact ⟨v, hv, sub (mem_erase.mp he).2, eq⟩
  obtain ⟨v, hv, he⟩ := hit
  have ew : v = w := by
    by_contra ne
    exact miss ⟨v, hv, mem_erase.mpr ⟨ne, he⟩⟩
  exact ⟨w, ew ▸ hv, sub hw, eq⟩

theorem negative_block (miss : ¬Hit s b) (h : Returns s (d \ b) fallback out) :
    Returns s d fallback out := by
  rcases h with ⟨v, hv, he, eq⟩ | ⟨miss', eq⟩
  · exact .inl ⟨v, hv, (mem_sdiff.mp he).1, eq⟩
  refine .inr ⟨?_, eq⟩
  rintro ⟨v, hv, he⟩
  exact miss' ⟨v, hv, mem_sdiff.mpr ⟨he, fun hb => miss ⟨v, hv, hb⟩⟩⟩

def Ready (A : I → Finset W) (tail : List ℕ) (p : Protocol (Finset W) (Option W)) :=
  Uses (Tests A) p ∧ ∀ s, p.path s = tail

def CanReturn (A : I → Finset W) (a : Finset W) (tail : List ℕ) :=
  ∀ d ⊆ a, d.card < capacity tail → ∀ fallback,
    ∃ p, Ready A tail p ∧ ∀ s, Returns s d fallback (p.output s)

noncomputable def replies (A : I → Finset W) (q : Fin m → I) (s : Finset W) :=
  fun i => answer A s (q i)

/-- The entire vector of questions is chosen at once. The proof builds
it by appending groups to the unanswered part, independently of replies. -/
theorem first_batch (full : AllSubsets A a) (rest : CanReturn A a tail)
    (hd : d ⊆ a) (size : d.card < (m + 1) * capacity tail) (fallback : Option W) :
    ∃ (q : Fin m → I) (next : (Fin m → Bool) → Protocol (Finset W) (Option W)),
      (∀ r, Ready A tail (next r)) ∧
        ∀ s, Returns s d fallback ((next (replies A q s)).output s) := by
  induction m generalizing d with
  | zero =>
    obtain ⟨p, h, ok⟩ := rest d hd (by simpa using size) fallback
    exact ⟨Fin.elim0, fun _ => p, fun _ => h, ok⟩
  | succ m ih =>
    by_cases small : d.card < capacity tail
    · obtain ⟨p, h, ok⟩ := rest d hd small fallback
      obtain ⟨i, _⟩ := full ∅ (empty_subset _)
      exact ⟨fun _ => i, fun _ => p, fun _ => h, ok⟩
    obtain ⟨b, sub, card⟩ := exists_subset_card_eq (le_of_not_gt small)
    obtain ⟨i, test⟩ := full b (sub.trans hd)
    have pos := capacity_pos tail
    obtain ⟨w, hw⟩ := card_pos.mp (card.symm ▸ pos : 0 < b.card)
    obtain ⟨yes, ready, good⟩ := rest _ ((erase_subset w b).trans (sub.trans hd))
      (by rw [card_erase_of_mem hw, card]; omega) (some w)
    obtain ⟨q, no, ready', good'⟩ := ih (sdiff_subset (s := d) (t := b) |>.trans hd)
      (by rw [card_sdiff_of_subset sub, card]; rw [Nat.succ_mul] at size; omega)
    refine ⟨Fin.cons i q, fun r => if r 0 then yes else no (fun j => r j.succ),
      fun r => ?_, fun s => ?_⟩
    · dsimp only
      split
      · exact ready
      · exact ready' _
    · simp only [replies, Fin.cons_zero, Fin.cons_succ]
      split
      · rename_i e
        exact positive_block sub hw (test ▸ answer_iff.mp e) (good s)
      · rename_i e
        exact negative_block (fun hb => e (answer_iff.mpr (test.symm ▸ hb))) (good' s)

end Mettapedia.Combinatorics.WitnessRigidity.RoundCapacity
