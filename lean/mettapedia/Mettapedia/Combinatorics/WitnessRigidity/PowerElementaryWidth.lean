import Mettapedia.Combinatorics.WitnessRigidity.PowerElementaryProfile

/-!
# The balanced cut attains the largest rank
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PowerElementary
open Finset PrefixRank
open scoped Classical

variable {n m q k r : ℕ}

open Matrix
variable (K : Type*) [Field K]

noncomputable def width (n k r : ℕ) := if n ≤ 1 then 1 else peak K n k r

theorem balanced_cap (h : 2 ≤ n) :
    peak K n k r ≤ cap (n/2) (n-n/2) k r := by
  unfold peak cap tick
  split_ifs <;> omega

theorem balance (hk : k ≤ n) (hr : 0 < r) (hn : 2 ≤ n) :
    (cut (table (r+1) (target K n k r)) (n/2)).rank = width K n k r := by
  have b : ∀ a b, a+b = n → a = n/2 → b = n-n/2 →
      (cut (table (r+1) (target K n k r)) a).rank = width K n k r := by
    intro a b e h g
    subst n
    rw [cut_eq_split (q := b)]
    change (actual K a b k r).rank = _
    have le := balanced_cap K (k := k) (r := r) hn
    rw [← g, ← h] at le
    rw [profile K (by omega) (by omega) hk hr,min_eq_left le,width,ite_eq_right (by omega)]
  exact b _ _ (by omega) rfl rfl

theorem endpoint (m q k r : ℕ) (zero : m = 0 ∨ q = 0) : (actual K m q k r).rank ≤ 1 := by
  rcases zero with rfl|rfl
  · simpa [Word] using rank_le_card_height (actual K 0 q k r)
  · simpa [Word] using rank_le_card_width (actual K m 0 k r)

theorem bounded (hk : k ≤ n) (hr : 0 < r) {w : ℕ} (hw : 0 < w) :
    Bounded (table (r+1) (target K n k r)) w ↔ width K n k r ≤ w := by
  constructor
  · intro test
    by_cases hn : n ≤ 1
    · rw [width,ite_eq_left hn]; exact hw
    · rw [← balance K hk hr (by omega)]
      exact test _ (by omega)
  · intro h
    rw [bounded_iff]
    intro m q e
    subst n
    change (actual K m q k r).rank ≤ w
    by_cases hz : m = 0 ∨ q = 0
    · exact (endpoint K _ _ _ _ hz).trans hw
    rw [profile K (by omega) (by omega) hk hr]
    rw [width,ite_eq_right (by omega)] at h
    exact (min_le_left _ _).trans h

end Mettapedia.Combinatorics.WitnessRigidity.PowerElementary
