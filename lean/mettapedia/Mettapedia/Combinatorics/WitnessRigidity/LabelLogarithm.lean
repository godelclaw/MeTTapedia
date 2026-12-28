import Mettapedia.Combinatorics.WitnessRigidity.LabelCoverUpper

/-!
# Explicit logarithmic bounds on the number of preselected labelings
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section


theorem binomial_pair (a r : ℕ) : a^(r+1) + (r+1)*a^r ≤ (a+1)^(r+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := Nat.mul_le_mul_right (a+1) ih
    rw [pow_succ (a+1) (r+1)]
    apply le_trans _ h
    rw [pow_succ a (r+1),pow_succ a r]
    nlinarith only [Nat.zero_le ((r+1)*a^r)]

theorem doubles {q : ℕ} (hq : 0 < q) : 2 * (q-1)^q ≤ q^q := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [Nat.succ_sub_one]
  apply le_trans _ (binomial_pair a a)
  rw [pow_succ]
  nlinarith only [Nat.zero_le (a^a)]

theorem decay {q m r : ℕ} (hq : 2 ≤ q) (h : m*q < 2^r) :
    m * (q * (q-1)^(q*r)) < q^(q*r) := by
  rw [← mul_assoc,pow_mul,pow_mul]
  have hh := Nat.mul_lt_mul_of_pos_right h (show 0 < ((q-1)^q)^r by
    have : 0 < q-1 := by omega
    positivity)
  rw [← mul_pow] at hh
  exact hh.trans_le (Nat.pow_le_pow_left (doubles (by omega)) r)

theorem slack (l : ℕ) : 4*l + 5 < 2^(2*l+4) := by
  induction l with
  | zero => decide
  | succ l ih =>
    rw [show 2*(l+1)+4 = 2*l+4+2 by omega,pow_add]
    omega

def width (k q : ℕ) := 4 * Nat.clog 2 (k*q) + 4

def copies (k q : ℕ) := k * (q * width k q) + 1

theorem enough {k q : ℕ} (hk : 0 < k) (hq : 2 ≤ q) :
    copies k q * q < 2^width k q := by
  let l := Nat.clog 2 (k*q)
  have he : k*q ≤ 2^l := Nat.le_pow_clog (by decide) _
  have hq' := (Nat.le_mul_of_pos_left q hk).trans he
  have hp : 0 < 2^l := by positivity
  have hm := Nat.mul_le_mul he hq'
  change (k * (q * (4*l + 4)) + 1) * q < 2^(4*l+4)
  calc
    _ = k*q*q*(4*l+4)+q := by ring
    _ ≤ 2^l * 2^l * (4*l + 4) + 2^l * 2^l :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hm) (by nlinarith)
    _ = 2^(2*l) * (4*l+5) := by rw [two_mul, pow_add]; ring
    _ < 2^(2*l) * 2^(2*l+4) := Nat.mul_lt_mul_of_pos_left (slack l) (by positivity)
    _ = _ := by rw [← pow_add]; congr 1; omega

/-- At fixed alphabet size this uses O(k log k) arbitrary maps. -/
theorem logarithmic (k q : ℕ) (hk : 0 < k) (hq : 2 ≤ q) :
    ∃ g : Fin (copies k q) → Fin (copies k q) → Fin q, Universal (Fin k) id g := by
  have : NeZero q := ⟨by omega⟩
  apply probabilistic (n := q * width k q)
  · simpa only [Fintype.card_fin] using decay hq (enough hk hq)
  · rw [Fintype.card_fin,Fintype.card_fin,copies]
    exact Nat.lt_succ_self _

theorem logarithmic_lower {B Y L : Type*} [Fintype B] (e : Fin 3 ↪ L)
    {d : B → Y} {g : B → Y → L} {k r : ℕ}
    (hk : 2*64^r ≤ k) (h : Universal (Fin k) d g) :
    (k/2)*r < Fintype.card B := by
  exact ramsey_lower e (by rw [Fintype.card_fin]; omega) h

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
