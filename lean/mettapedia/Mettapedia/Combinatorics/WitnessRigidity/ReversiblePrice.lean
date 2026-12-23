import Mettapedia.Combinatorics.WitnessRigidity.ReversibleCovering
import Mettapedia.Combinatorics.WitnessRigidity.ReversibleOnline

/-!
# Static answers, carried answers and the price of retaining uncertainty

With k members among k+2 positions and at most two answers per world,
retaining even two possible worlds at one state costs a factor k/3
in memory for k at least four. The more expensive implementation can
retain three possibilities at every state.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Reversible.Selection

open Finset

variable {I : Type*} [DecidableEq I] [Fintype I] {k r : ℕ}

theorem static_iff (pos : 0 < k) (cap : k ≤ Fintype.card I) :
    (∃ p : Finset I, p.card ≤ r ∧ ∀ s : Finset I, s.card = k → ∃ i ∈ s, i ∈ p) ↔
      Fintype.card I - k + 1 ≤ r := by
  constructor
  · rintro ⟨p,le,all⟩
    by_contra! h
    have big : k ≤ (univ \ p).card := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ]
      omega
    obtain ⟨v,hv,eq⟩ := exists_subset_card_eq big
    obtain ⟨i,hi,mem⟩ := all v eq
    exact (mem_sdiff.mp (hv hi)).2 mem
  intro le
  obtain ⟨v,sub,e⟩ := exists_subset_card_eq
    (show k-1 ≤ (univ : Finset I).card by rw [card_univ]; omega)
  refine ⟨univ \ v,by rw [card_sdiff_of_subset sub,card_univ]; omega,fun s eq => ?_⟩
  by_contra! no
  have inside : s ⊆ v := by
    intro i hi
    by_contra bad
    exact no i hi (mem_sdiff.mpr ⟨mem_univ _,bad⟩)
  have := card_le_card inside
  omega

theorem ratio (k : ℕ) : (k+2).choose 3 * 3 = (k+2).choose 2 * k := by
  simpa using Nat.choose_succ_right_eq (k+2) 2

theorem two_answers (large : 4 ≤ k) :
    price (k+2) k 2 = (k+2).choose 2 := by
  unfold price
  rw [show max 1 (k+1-2) = k-1 by omega,← Nat.choose_symm (show k-1 ≤ k+2 by omega),
    ← Nat.choose_symm (show k ≤ k+2 by omega),show k+2-(k-1) = 3 by omega,
    show k+2-k = 2 by omega]
  exact min_eq_right (Nat.le_of_mul_le_mul_right (by
    rw [ratio]; exact Nat.mul_le_mul_left _ (by omega)) (by decide : 0 < 3))

theorem second_world (large : 2 ≤ k) {w : ℕ} (demand : 2 ≤ w) :
    feasible (k+2) k 2 r w ↔ (k+2).choose 3 ≤ r ∧ w ≤ 3 := by
  constructor
  · rintro ⟨l,_,le,hit,cost,weak⟩
    by_cases eq : l = k
    · simp [eq] at weak
      omega
    rw [← Nat.choose_symm (show l ≤ k+2 by omega),show k+2-l = 3 by omega] at cost
    rw [show k+2-l = 3 by omega,show k-l = 1 by omega,Nat.choose_one_right] at weak
    exact ⟨cost,weak⟩
  rintro ⟨le,small⟩
  refine ⟨k-1,by omega,by omega,by omega,?_,?_⟩
  · rwa [← Nat.choose_symm (show k-1 ≤ k+2 by omega),show k+2-(k-1) = 3 by omega]
  rwa [show k+2-(k-1) = 3 by omega,show k-(k-1) = 1 by omega,Nat.choose_one_right]

end Mettapedia.Combinatorics.WitnessRigidity.Reversible.Selection
