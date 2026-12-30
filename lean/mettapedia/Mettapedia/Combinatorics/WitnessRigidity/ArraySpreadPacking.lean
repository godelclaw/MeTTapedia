import Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadBlock

/-!
# A finite partition into spread blocks with bounded waste
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
open Finset Module
open scoped Classical

noncomputable section

variable {I J K : Type} {S T U V W X Y : Finset J} {i j : I} {x y : J}
variable {d n m t k r a b h l q p u v s : ℕ} {G H A B : Finset I} {Z F : I → Finset J}


variable {P Q : Finset I × Finset J} {L : Finset (Finset I × Finset J)}


theorem Packed.prepend (h : Packed (G \ P.1) Z r p n d L)
    (hp : Block G Z r P) (hl : n ≤ p * r^d * P.1.card) :
    Packed G Z r p n d (insert P L) := by
  have hn : P ∉ L := by
    intro he
    obtain ⟨i,hi⟩ := hp.live
    exact (mem_sdiff.mp ((h.block P he).sub hi)).2 hi
  constructor
  · intro Q hq
    rcases mem_insert.mp hq with rfl|hq
    · exact hp
    exact (h.block _ hq).enlarge sdiff_subset
  · intro Q hq
    rcases mem_insert.mp hq with rfl|hq
    · exact hl
    exact h.large _ hq
  · intro f
    rw [sum_insert hn,← sum_sdiff hp.sub (f := f),add_comm]
    exact Nat.add_le_add_right (h.budget f) _
  rw [mass,sum_insert hn]
  have he := h.remainder
  unfold mass at he
  linarith [congrArg (p * ·) (card_sdiff_add_card_eq_card hp.sub)]

theorem packing [Fintype J] (hz : ∀ i ∈ G, (Z i).card ≤ d)
    (hr : 0 < r) (p n : ℕ) : ∃ L, Packed G Z r p n d L := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    by_cases hn : p*G.card ≤ n
    · exact ⟨∅,by constructor <;> simp [hn,mass]⟩
    have hg : G.Nonempty := card_pos.mp (by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,mul_zero] at hn
      omega)
    obtain ⟨P,hp,hl⟩ := extract hg hz hr
    have hs : G \ P.1 ⊂ G := by
      obtain ⟨i,hi⟩ := hp.live
      exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hp.sub hi))).2 hi⟩
    obtain ⟨L,hL⟩ := ih _ hs (fun i hi => hz i (hs.1 hi))
    exact ⟨_,hL.prepend hp (by rw [mul_assoc]; exact (le_of_not_ge hn).trans (Nat.mul_le_mul_left _ hl))⟩

theorem Packed.mass_le (h : Packed G Z r p n d L) : mass L ≤ G.card := by
  simpa only [sum_const,smul_eq_mul,mul_one,mass] using h.budget (fun _ => 1)

theorem Packed.count (h : Packed G Z r p n d L) (hg : G.card ≤ n) (hn : 0 < n) :
    L.card ≤ p*r^d := by
  have he := sum_le_sum (s := L) h.large
  rw [sum_const,smul_eq_mul,← mul_sum] at he
  exact Nat.le_of_mul_le_mul_right (he.trans (Nat.mul_le_mul_left _ (h.mass_le.trans hg))) hn

end

end Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
