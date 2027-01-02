import Mettapedia.Combinatorics.WitnessRigidity.WalkMixAtom

/-!
# Simultaneous pointwise bounds for up to p independent residues
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WalkMix
open Finset CrossRead
open scoped Classical

noncomputable section

variable {p : ℕ} [NeZero p]

variable {D : Type} [Fintype D]

theorem compound (p : ℕ) [NeZero p] (n : ℕ) :
    ((p:ℚ)^2 - n) * (1 + 1/(p:ℚ)^2)^n ≤ (p:ℚ)^2 := by
  have hp : (0:ℚ) < p := by exact_mod_cast (NeZero.pos p)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ' (1+1/(p:ℚ)^2) n,← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) ih
    field_simp
    linarith [Nat.cast_nonneg (α := ℚ) n]

theorem factor {d : ℕ} (h : d ≤ p) :
    ((p:ℚ)-1) * (1 + 1/(p:ℚ)^2)^d ≤ p := by
  have hp : (0:ℚ) < p := by exact_mod_cast (NeZero.pos p)
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc]
  have he : (p:ℚ)*(p-1) ≤ (p:ℚ)^2 - d := by
    have hh : (d:ℚ) ≤ p := by exact_mod_cast h
    linarith
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans
    ((compound p d).trans_eq (sq _))

theorem product (h : Fintype.card D ≤ p) (v : D → ZMod p) :
    (p-1) * p^Fintype.card D * (∏ i, (bin (steps p) (v i)).card) ≤
      p * (2^steps p)^Fintype.card D := by
  have hp : 1 ≤ (p:ℚ) := by exact_mod_cast (NeZero.one_le (n := p))
  have hh := prod_le_prod₀ (s := (univ : Finset D)) (fun _ _ => by positivity) (fun i _ => atom (v i))
  have ht := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hp)
  rw [prod_mul_distrib,prod_const,prod_const,card_univ,mul_pow,← mul_assoc,
    ← mul_assoc] at ht
  have he := ht.trans (mul_le_mul_of_nonneg_right (factor h) (by positivity))
  rw [← Nat.cast_one,← Nat.cast_sub (NeZero.one_le (n := p))] at he
  exact_mod_cast he

end

end Mettapedia.Combinatorics.WitnessRigidity.WalkMix
