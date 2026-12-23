import Mettapedia.Combinatorics.WitnessRigidity.ReversibleMinimum

/-!
# Exact memory for a bounded number of answers per current set

For k members among n positions and a limit of b different answers per
set, the optimal memory is the smaller of the binomial coefficients at
k and max(1,k+1-b). At b = 1 even an implementation with arbitrary
history dependence must pay for remembering the whole set.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Reversible.Selection

open scoped Pointwise
open Equiv Finset MulAction

theorem rising {n a l : ℕ} (le : a ≤ l) (small : l ≤ n/2) : n.choose a ≤ n.choose l := by
  induction l, le using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem endpoints {n a l k : ℕ} (lo : a ≤ l) (hi : l ≤ k) (cap : k ≤ n) :
    min (n.choose a) (n.choose k) ≤ n.choose l := by
  by_cases small : l ≤ n/2
  · exact (min_le_left ..).trans (rising lo small)
  apply (min_le_right ..).trans
  rw [← Nat.choose_symm cap,← Nat.choose_symm (hi.trans cap)]
  exact rising (by omega) (by omega)

def price (n k b : ℕ) := min (n.choose (max 1 (k+1-b))) (n.choose k)

variable {I A : Type*} [LinearOrder I] [Fintype I] {s : Finset I}
    {letter : A → Perm I} {l b r : ℕ}

theorem use_size (letter : A → Perm I) (pos : 0 < l) (le : l ≤ s.card)
    (hit : s.card < l+b) (room : (Fintype.card I).choose l ≤ r) :
    attainable letter s b r := by
  obtain ⟨t,sub,e⟩ := exists_subset_card_eq le
  have ne := card_pos.mp (e.symm ▸ pos : 0 < t.card)
  refine ⟨orbit (Perm I) t,inferInstance,minimum letter ne,?_,minimum_ok ne sub letter,
    minimum_limited ne sub (by omega) letter⟩
  rwa [orbit_size,e]

theorem frontier (gen : generates letter) (ne : s.Nonempty) (pos : 0 < b) :
    attainable letter s b r ↔ price (Fintype.card I) s.card b ≤ r := by
  constructor
  · rintro ⟨M,fin,K,bound,ok,few⟩
    obtain ⟨u,le,sub⟩ := few s
    obtain ⟨l,hl,cap,hit,cost⟩ := necessary gen ok le sub
    exact (endpoints (a := max 1 (s.card+1-b)) (by omega) cap
      (card_le_univ s)).trans (cost.trans bound)
  · intro h
    have := card_pos.mpr ne
    unfold price at h
    rcases min_le_iff.mp h with lo|hi
    · exact use_size letter (by omega) (by omega) (by omega) lo
    exact use_size letter this le_rfl (by omega) hi

theorem consistent (gen : generates letter) (ne : s.Nonempty) :
    attainable letter s 1 r ↔ (Fintype.card I).choose s.card ≤ r := by
  rw [frontier gen ne (by decide),price]
  have := card_pos.mpr ne
  simp [max_eq_right (show 1 ≤ s.card by omega)]

end Mettapedia.Combinatorics.WitnessRigidity.Reversible.Selection
