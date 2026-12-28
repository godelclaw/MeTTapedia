import Mettapedia.Combinatorics.WitnessRigidity.PrefixScheme

/-!
# Balanced parity as a tree of conjunctions, disjunctions and negations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula
open Finset CrossRead ProbeProjection.Rows
open scoped Classical

noncomputable section

open Form

variable {Y : Type*}

def exclusive (a b : Form Y Bool) :=
  join (meet a (neg b)) (meet (neg a) b)

def digit (v : Bool) : Fin 2 := if v then 1 else 0

theorem digit_injective : Function.Injective digit := by
  intro a b
  cases a <;> cases b <;> decide

theorem digit_exclusive (a b : Form Y Bool) (y : Bits Y) :
    digit ((exclusive a b).eval id y) = digit (a.eval id y) + digit (b.eval id y) := by
  simp only [exclusive,eval]
  cases a.eval id y <;> cases b.eval id y <;> decide

theorem small_split (S : Finset Y) {m : ℕ} (h : S.card ≤ m*2) :
    ∃ U ⊆ S, U.card ≤ m ∧ (S \ U).card ≤ m := by
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq (min_le_left S.card m)
  refine ⟨U,hu,by omega,?_⟩
  rw [card_sdiff_of_subset hu]
  omega

/-- An empty term is represented by false. In a split, each child is
printed twice. The bound counts all four occurrences. -/
theorem parity (k : ℕ) (S : Finset Y) (hk : S.card ≤ 2^k) :
    ∃ a : Form Y Bool, a.size + 2 ≤ 3 * 4^k ∧
      ∀ y, digit (a.eval id y) = ∑ i ∈ S, digit (y i) := by
  induction k generalizing S with
  | zero =>
    by_cases h : S = ∅
    · exact ⟨bit false,by simp [size],by simp [h,eval,digit]⟩
    obtain ⟨i,rfl⟩ := card_eq_one.mp
      (show S.card = 1 by have := card_pos.mpr (nonempty_iff_ne_empty.mpr h); simp at hk; omega)
    exact ⟨atom i,by simp [size],by simp [eval]⟩
  | succ k ih =>
    rw [pow_succ] at hk
    obtain ⟨U,hu,hc,hd⟩ := small_split S hk
    obtain ⟨a,ha,ea⟩ := ih U hc
    obtain ⟨b,hb,eb⟩ := ih (S \ U) hd
    refine ⟨exclusive a b,?_,?_⟩
    · simp only [exclusive,size,pow_succ]
      omega
    · intro y
      rw [digit_exclusive,ea,eb,add_comm]
      exact sum_sdiff hu

theorem linear_bit [Fintype Y] (k : ℕ) (hk : Fintype.card Y ≤ 2^k) (v : Y → Fin 2) :
    ∃ a : Form Y Bool, a.size + 2 ≤ 3 * 4^k ∧
      ∀ y, digit (a.eval id y) = ∑ i, if y i then v i else 0 := by
  let S := univ.filter (fun i => v i = 1)
  obtain ⟨a,ha,ea⟩ := parity k S ((card_le_univ _).trans hk)
  refine ⟨a,ha,fun y => ?_⟩
  rw [ea]
  unfold S
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  have : v i = 0 ∨ v i = 1 := by omega
  rcases this with e|e <;> simp [e,digit]

end

end Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula
