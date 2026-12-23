import Mettapedia.Combinatorics.WitnessRigidity.ControllerClock
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log

/-!
# Exact memory with a free cyclic clock for the binary ruler sequence

Reading the positions backwards, the next action is the exponent of two
dividing the remaining length. A shift P matches exactly the last
2^v₂(P) - 1 positions. Optimizing over shifts compatible with the clock
gives a closed formula involving the lowest clock bit and the highest
memory bit.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Controller.Clock
variable {x P n p r : ℕ}

def orderTwo (n : ℕ) := n.factorization 2

def low (n : ℕ) := 2 ^ orderTwo n

def high (n : ℕ) := 2 ^ Nat.log 2 n

theorem dvd_order {n k : ℕ} (hn : 0 < n) :
    2^k ∣ n ↔ k ≤ orderTwo n :=
  Nat.prime_two.pow_dvd_iff_le_factorization hn.ne'

theorem exact_order {n k : ℕ} (hn : 0 < n) (yes : 2^k ∣ n) (no : ¬ 2^(k+1) ∣ n) :
    orderTwo n = k := by
  rw [dvd_order hn] at yes no
  omega

theorem low_dvd (n : ℕ) : low n ∣ n := Nat.ordProj_dvd n 2

theorem low_pos (n : ℕ) : 0 < low n := Nat.two_pow_pos _

theorem low_le (h : 0 < n) : low n ≤ n := Nat.le_of_dvd h (low_dvd n)

theorem low_add (pos : 0 < x) (lt : x < low P) :
    orderTwo x = orderTwo (x+P) := by
  have smaller : orderTwo x < orderTwo P :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ((low_le pos).trans_lt lt)
  have div : 2 ^ (orderTwo x + 1) ∣ P :=
    (pow_dvd_pow 2 smaller).trans (low_dvd P)
  symm
  apply exact_order (by omega)
  · exact dvd_add (low_dvd x) ((pow_dvd_pow 2 smaller.le).trans (low_dvd P))
  · intro h
    have := (dvd_order pos).mp ((Nat.dvd_add_iff_left div).mpr h)
    omega

theorem low_break (pos : 0 < P) : orderTwo (low P) ≠ orderTwo (low P+P) := by
  have same : orderTwo (low P) = orderTwo P := by
    simp [orderTwo,low,Nat.prime_two.factorization_pow]
  obtain ⟨j,hj⟩ := low_dvd P
  have odd : ¬ 2 ∣ j := by
    intro h
    have div : 2^(orderTwo P+1) ∣ P := by
      conv_rhs => rw [hj]
      rw [pow_succ]
      exact Nat.mul_dvd_mul_left _ h
    have := (dvd_order pos).mp div
    omega
  have next : 2^(orderTwo P+1) ∣ low P+P := by
    have eq : low P+P = low P*(1+j) := by rw [Nat.mul_add,Nat.mul_one,← hj]
    rw [eq,pow_succ]
    exact Nat.mul_dvd_mul_left _ (show 2 ∣ 1+j by omega)
  have := (dvd_order (show 0 < low P+P by omega)).mp next
  omega

/-- The suffix after filling L table positions permits shift P exactly
when its length is strictly smaller than the low bit of P. -/
theorem suffix_iff {L : ℕ} (pos : 0 < P) (bound : P ≤ L) :
    (∀ i, L ≤ i → i < n → orderTwo (n-i) = orderTwo (n-(i-P))) ↔ n < L + low P := by
  constructor
  · intro ok
    by_contra! h
    have hp := low_pos P
    have bad := ok (n-low P) (by omega) (by omega)
    rw [show n-(n-low P) = low P by omega,show n-(n-low P-P) = low P+P by omega] at bad
    exact low_break pos bad
  · intro le i big lt
    rw [show n-(i-P) = n-i+P by omega]
    exact low_add (by omega) (by omega)

theorem low_mul (hp : 0 < p) (hr : 0 < r) : low (p*r) = low p * low r := by
  simp [low,orderTwo,Nat.factorization_mul hp.ne' hr.ne',pow_add]

theorem low_high (r : ℕ) : low (high r) = high r := by
  simp [low,high,orderTwo,Nat.prime_two.factorization_pow]

theorem period_bound (hp : 0 < p) (pos : 0 < P) (bound : P ≤ p*r) (div : p ∣ P) :
    low P ≤ low p * high r := by
  obtain ⟨k,rfl⟩ := div
  have hk : 0 < k := Nat.pos_of_mul_pos_left pos
  have le : k ≤ r := (Nat.mul_le_mul_left_iff hp).mp bound
  rw [low_mul hp hk]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_log_of_pow_le (by decide : 1 < 2) ((low_le hk).trans le)))

theorem ruler (hp : 0 < p) (hr : 0 < r) (n : ℕ) :
    (∃ K : Clock p r ℕ, ∀ i < n, K.emit i = orderTwo (n-i)) ↔
      n < p*r + low p * high r := by
  rw [trace_iff (fun i => orderTwo (n-i))]
  constructor
  · rintro ⟨P,pos,le,div,same⟩
    exact ((suffix_iff pos le).mp same).trans_le
      (Nat.add_le_add_left (period_bound hp pos le div) _)
  · intro le
    have pos : 0 < high r := Nat.two_pow_pos _
    have bound : p * high r ≤ p*r := Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hr.ne')
    refine ⟨p*high r,Nat.mul_pos hp pos,bound,dvd_mul_right ..,(suffix_iff (Nat.mul_pos hp pos) bound).mpr ?_⟩
    rwa [low_mul hp pos,low_high]

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Controller.Clock
