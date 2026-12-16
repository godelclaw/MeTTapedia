import Mettapedia.Combinatorics.WitnessRigidity.Isolation

/-!
# Reading one digit for every nontrivial rational bias

A rational bias is specified by relatively prime positive integer
weights a and b. For distinct weights, a²+b² contains at most
one factor of two. Its odd part is greater than one and coprime
to 2ab. This supplies a modulus with no factorization.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Binary

variable {a b k : ℕ}

structure Bias (a b : ℕ) : Prop where
  pos₀ : 0 < a
  pos₁ : 0 < b
  different : a ≠ b
  reduced : a.Coprime b

def radix (a b : ℕ) :=
  if same a b % 2 = 0 then same a b / 2 else same a b

theorem Bias.lower (h : Bias a b) : 5 ≤ same a b := by
  have ha := h.pos₀
  have hb := h.pos₁
  have hn := h.different
  unfold same
  rcases lt_or_gt_of_ne hn with e|e
  · have := Nat.pow_le_pow_left (by omega : 2 ≤ b) 2
    have := Nat.pow_le_pow_left (by omega : 1 ≤ a) 2
    omega
  · have := Nat.pow_le_pow_left (by omega : 2 ≤ a) 2
    have := Nat.pow_le_pow_left (by omega : 1 ≤ b) 2
    omega

theorem Bias.large (h : Bias a b) : 1 < radix a b := by
  have := h.lower
  unfold radix
  split <;> omega

theorem radix_dvd (a b : ℕ) : radix a b ∣ same a b := by
  unfold radix
  split
  · exact ⟨2,by rw [Nat.mul_comm]; omega⟩
  · exact dvd_refl _

theorem Bias.coprime (h : Bias a b) : a.Coprime (same a b) ∧ b.Coprime (same a b) := by
  have h₀ : (a^2).Coprime (same a b) :=
    Nat.coprime_self_add_right.mpr (h.reduced.pow 2 2)
  have h₁ : (b^2).Coprime (same a b) :=
    Nat.coprime_add_self_right.mpr (h.reduced.symm.pow 2 2)
  rw [Nat.coprime_pow_left_iff (by decide : 0 < 2)] at h₀ h₁
  exact ⟨h₀,h₁⟩

private theorem odd_square {n : ℕ} (h : n.Coprime 2) : n^2 % 4 = 1 := by
  rw [Nat.coprime_two_right,Nat.odd_iff] at h
  rw [Nat.pow_mod]
  rcases (show n%4 = 1 ∨ n%4 = 3 by omega) with e|e <;> rw [e]

theorem Bias.odd (h : Bias a b) : Odd (radix a b) := by
  rw [Nat.odd_iff,radix]
  split
  · rename_i he
    have d := Nat.dvd_of_mod_eq_zero he
    have ha := odd_square (h.coprime.1.of_dvd_right d)
    have hb := odd_square (h.coprime.2.of_dvd_right d)
    unfold same
    omega
  · omega

theorem Bias.unit (h : Bias a b) (m e k : ℕ) :
    (multiplier m e k a b).Coprime (radix a b ^ (2*k)) := by
  have hd := radix_dvd a b
  have ha := h.coprime.1.of_dvd_right hd
  have hb := h.coprime.2.of_dvd_right hd
  have ht := Nat.coprime_two_left.mpr h.odd
  exact (hb.mul_left ((ha.mul_left hb).pow_left m) |>.mul_left
    (((ht.mul_left ha).mul_left hb).pow_left _)).pow_right _

/-- All arithmetic in the decoder uses integers of polynomial bit length
for the choice k = floor(m/2)+1 and any fixed rational bias. -/
def decode (m e k a b W : ℕ) : ℕ :=
  let n := radix a b ^ (2*k)
  let y := W / same a b ^ (e*k)
  let c := multiplier m e k a b
  ((y : ZMod n) * (c : ZMod n)⁻¹).val

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem Edges.decode (G : Edges V E) (h : Bias a b)
    (hk : Fintype.card V < 2*k) :
    Binary.decode (Fintype.card V) (Fintype.card E) k a b
      (partition (G.words k) (uniform a b)) = G.sets.card := by
  let m := Fintype.card V
  let e := Fintype.card E
  let n := radix a b ^ (2*k)
  let y := partition (G.words k) (uniform a b) / same a b ^ (e*k)
  let c := multiplier m e k a b
  have h₀ : 0 < same a b := by have := h.lower; omega
  have hy : y ≡ c * G.sets.card [MOD n] :=
    Nat.ModEq.of_dvd (pow_dvd_pow_of_dvd (radix_dvd a b) _) (G.readout k a b h₀)
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hy
  have hc : IsUnit (c : ZMod n) := (ZMod.isUnit_iff_coprime c n).mpr (h.unit m e k)
  have hs : G.sets.card < n := by
    have h₁ : G.sets.card ≤ 2^m := by
      simpa only [Fintype.card_finset] using card_le_univ G.sets
    exact h₁.trans_lt ((Nat.pow_lt_pow_right (by decide : 1 < 2) hk).trans_le
      (Nat.pow_le_pow_left h.large _))
  change ((y : ZMod n) * (c : ZMod n)⁻¹).val = _
  rw [he,Nat.cast_mul,mul_right_comm,ZMod.mul_inv_of_unit _ hc,one_mul,
    ZMod.val_natCast_of_lt hs]

end Binary

end Mettapedia.Combinatorics.WitnessRigidity
