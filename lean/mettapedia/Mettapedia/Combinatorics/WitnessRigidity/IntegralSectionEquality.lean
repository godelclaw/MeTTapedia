import Mettapedia.Combinatorics.WitnessRigidity.IntegralSectionBinary

/-!
# Equality in the fractional bound forces a constant diagonal
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
open Finset SignedMarginal
open LocalDistribution (Agrees)
open scoped Classical

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → ℤ}
variable {F : Visible V}

noncomputable section

variable {P Q : Operator V A} {D E : ℤ}

theorem slope_pos {r : ℕ} (h : 1 < r) : 0 < slope r := by
  apply sub_pos.mpr
  simpa only [pow_one] using pow_lt_pow_right₀ (by decide : (1 : ℤ) < 2) h

def Tight (V A : Type*) [Fintype V] [Fintype A] (D C : ℤ) :=
  (Fintype.card A : ℤ) ^ Fintype.card V * D +
    slope (Fintype.card V) * (D * (((Fintype.card A - 1) ^ Fintype.card V : ℕ) : ℤ)) =
    (Fintype.card A : ℤ) ^ Fintype.card V * C

theorem Scaled.equal_columns {C : ℤ} (hp : Scaled (boundary univ) D P)
    (hb : Budget P C) (ht : Tight V A D C) (a : V → A) :
    D + slope (Fintype.card V) * deficit D P a = C := by
  have hh (b : V → A) (_ : b ∈ univ) : D + slope (Fintype.card V) * deficit D P b ≤ C :=
    (hp.column b).trans (budget_iff.mp hb b)
  refine (sum_eq_sum_iff_of_le hh).mp ?_ a (mem_univ _)
  rw [sum_add_distrib,← mul_sum,hp.total a,sum_const,sum_const,
    card_univ,nsmul_eq_mul,nsmul_eq_mul,Fintype.card_fun,Nat.cast_pow]
  exact ht

theorem Scaled.equal_deficits {C : ℤ} (hp : Scaled (boundary univ) D P)
    (hb : Budget P C) (ht : Tight V A D C) (h : 1 < Fintype.card V) (a b : V → A) :
    deficit D P a = deficit D P b :=
  mul_left_cancel₀ (slope_pos h).ne'
    (add_left_cancel ((hp.equal_columns hb ht a).trans (hp.equal_columns hb ht b).symm))

theorem necessary [Nonempty A] {N : ℕ} {C : ℤ} (d : V → A)
    (h : 1 < Fintype.card V) (hc : Feasible V A N C) (ht : Tight V A N C) :
    Fintype.card A ^ Fintype.card V ∣ N := by
  obtain ⟨P,hp,hb⟩ := hc
  have hd : ((Fintype.card A ^ Fintype.card V : ℕ) : ℤ) ∣
      ((N * (Fintype.card A - 1) ^ Fintype.card V : ℕ) : ℤ) := by
    refine ⟨deficit N P d,?_⟩
    rw [Nat.cast_mul,← hp.total d]
    simp_rw [hp.equal_deficits hb ht h _ d]
    rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun]
  have hq : Nat.Coprime (Fintype.card A) (Fintype.card A - 1) :=
    (Nat.coprime_self_sub_right Fintype.card_pos).mpr (Nat.coprime_one_right _)
  exact (hq.pow _ _).dvd_of_dvd_mul_right (Int.natCast_dvd_natCast.mp hd)

/-- The continuous optimum occurs at exactly the multiples of the
number of input words. This also covers nonbinary alphabets. -/
theorem tight_iff [Nonempty V] [Nonempty A] {N : ℕ} (d : V → A)
    (h : 1 < Fintype.card V) :
    (∃ C, Feasible V A N C ∧ Tight V A N C) ↔
      Fintype.card A ^ Fintype.card V ∣ N := by
  constructor
  · rintro ⟨_,hc,ht⟩
    exact necessary d h hc ht
  · rintro ⟨b,rfl⟩
    rw [Nat.cast_mul,Nat.cast_pow]
    refine ⟨_,(uniform d b).1,?_⟩
    unfold Tight
    rw [mul_add,mul_left_comm _ (slope _),mul_assoc _ (b : ℤ),mul_comm (b : ℤ)]

end

end Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
