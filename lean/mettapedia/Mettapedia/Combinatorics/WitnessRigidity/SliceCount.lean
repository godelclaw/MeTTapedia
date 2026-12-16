import Mettapedia.Combinatorics.WitnessRigidity.Encoded
import Mettapedia.Combinatorics.WitnessRigidity.Residues

/-!
# The spectrum of a ternary slice

The weight of a check on k of the latent bits depends on a single
distinction. Is its target the exceptional residue −k modulo three?
At relative weight 5/4 there are exactly two possibilities up to
complementing all the checked bits.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {J : Type*} [DecidableEq J] {U S : Finset J} {a : F}

theorem bit_sum (S z : Finset J) :
    (∑ j ∈ S, bit F j z) = ((z ∩ S).card : F) := by
  unfold bit
  rw [sum_ite_mem S z (fun _ => (1 : F)), inter_comm]
  simp

private def tally (S : Finset J) (a : F) (z : Finset J) : F :=
  (2-a) + ∑ j ∈ z, bit F j S

private theorem tally_linear (S : Finset J) (a : F) : LinearForm (tally S a) :=
  ⟨2-a,fun j => bit F j S, fun _ => rfl⟩

private theorem tally_slope (S : Finset J) (a : F) (j : J) :
    slope (tally S a) j = bit F j S := by simp [slope,tally]

private theorem tally_relevant (h : S ⊆ U) (a : F) :
    relevant U (tally S a) = S := by
  ext j
  simp [relevant,tally_slope,bit]
  exact fun hj => h hj

private theorem tally_centre (h : S ⊆ U) (a : F) :
    centre U (tally S a) = 2 - (a + S.card) := by
  unfold centre
  simp_rw [tally_slope]
  rw [bit_sum,inter_eq_left.mpr h]
  simp [tally, sub_sub]

private theorem tally_count (U S : Finset J) (a : F) :
    misses U (tally S a) = (slice U S a).card := by
  unfold misses slice miss tally
  rw [card_filter]
  apply sum_congr rfl
  intro z _
  rw [bit_sum, inter_comm S z]
  exact (show ∀ u v : F, (if 2-u+v = 2 then 1 else 0 : ℕ) =
    (if v = u then 1 else 0) by decide) a _

theorem slice_formula (h : S ⊆ U) (a : F) :
    (2:ℤ)^S.card * (3 * ((slice U S a).card : ℤ) - 2^U.card) =
      2^U.card * ((-1)^S.card * contrast (2 - (a + S.card))) := by
  have he := (tally_linear S a).residue_count U
  rw [tally_relevant h,tally_centre h,tally_count] at he
  exact he

theorem slice_second (h : S ⊆ U) (a : F) :
    16 * (slice U S a).card = 5 * 2^U.card ↔
      (S.card = 4 ∧ a ≠ 2) ∨ (S.card = 5 ∧ a = 1) := by
  have e := slice_formula h a
  have hn : (2:ℤ)^U.card ≠ 0 := pow_ne_zero _ (by decide)
  have hc : (16:ℤ)*(slice U S a).card = 5 * 2^U.card ↔
      16 * (slice U S a).card = 5 * 2^U.card := by
    conv => rhs; rw [← Int.ofNat_inj]
    simp only [Int.natCast_mul, Int.natCast_pow, Nat.cast_ofNat]
  rw [← hc]
  constructor
  · intro hb
    have ht : (2:ℤ)^S.card =
        -16 * ((-1)^S.card * contrast (2 - (a + S.card))) := by
      apply mul_left_cancel₀ hn
      linear_combination -16 * e + 3 * (2:ℤ)^S.card * hb
    have ha := congrArg Int.natAbs ht
    simp only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_neg,
      Int.natAbs_one, one_pow, one_mul] at ha
    unfold contrast at ha
    split at ha
    · rename_i he
      have hk : S.card = 5 := Nat.pow_right_injective (a := 2) (by decide) ha
      rw [hk] at he
      exact Or.inr ⟨hk, (show ∀ u : F, 2 - (u + ((5:ℕ):F)) = 2 → u = 1 by decide) a he⟩
    · rename_i he
      have hk : S.card = 4 := Nat.pow_right_injective (a := 2) (by decide) ha
      rw [hk] at he
      exact Or.inl ⟨hk, (show ∀ u : F, 2 - (u + ((4:ℕ):F)) ≠ 2 → u ≠ 2 by decide) a he⟩
  · rintro (⟨he,ne⟩|⟨he,rfl⟩)
    · rw [he, (show ∀ u : F, u ≠ 2 → contrast (2 - (u + ((4:ℕ):F))) = -1 by decide) a ne] at e
      norm_num at e
      linarith
    · rw [he, show contrast (2 - (1 + ((5:ℕ):F))) = 2 from by decide] at e
      norm_num at e
      linarith

end Mettapedia.Combinatorics.WitnessRigidity
