import Mettapedia.Combinatorics.WitnessRigidity.IntegralSectionOpposite

/-!
# A universal denominator-dependent lower bound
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

def slope (r : ℕ) : ℤ := 2 ^ r - 2

theorem slope_nonneg {r : ℕ} (h : 0 < r) : 0 ≤ slope r := by
  apply sub_nonneg.mpr
  simpa only [pow_one] using pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) h

def Budget (P : Operator V A) (L : ℤ) := ∀ w, variation (P w) ≤ L * variation w

def Feasible (V A : Type*) [Fintype V] [DecidableEq V] [Fintype A] (D L : ℤ) :=
  ∃ P : Operator V A, Scaled (boundary univ) D P ∧ Budget P L

def Best (V A : Type*) [Fintype V] [DecidableEq V] [Fintype A] (D L : ℤ) :=
  Feasible V A D L ∧ ∀ C, Feasible V A D C → L ≤ C

theorem budget_iff {L : ℤ} :
    Budget P L ↔ ∀ a, variation (P (atom a)) ≤ L := by
  constructor
  · intro h a
    simpa only [single,mul_one] using h (atom a)
  · intro h w
    unfold variation
    simp_rw [linear P w]
    apply le_trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro a _
    simp_rw [abs_mul,← mul_sum]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (h a) (abs_nonneg _)

theorem Scaled.pigeonhole (hp : Scaled (boundary univ) D P) (d : V → A)
    {k : ℤ} (h : (k - 1) * (Fintype.card A : ℤ) ^ Fintype.card V <
      D * (((Fintype.card A - 1) ^ Fintype.card V : ℕ) : ℤ)) :
    ∃ a, k ≤ deficit D P a := by
  by_contra! hh
  have he := sum_le_card_nsmul univ (deficit D P) (k-1)
    (fun a _ => Int.le_sub_one_of_lt (hh a))
  rw [hp.total d,card_univ,nsmul_eq_mul,Fintype.card_fun,Nat.cast_pow,mul_comm _ (k - 1)] at he
  exact h.not_ge he

/-- Take k equal to the ceiling of the average diagonal deficit. -/
theorem lower [Nonempty V] (d : V → A) {k L : ℤ}
    (h : (k - 1) * (Fintype.card A : ℤ) ^ Fintype.card V <
      D * (((Fintype.card A - 1) ^ Fintype.card V : ℕ) : ℤ))
    (hl : Feasible V A D L) : D + slope (Fintype.card V) * k ≤ L := by
  obtain ⟨P,hp,hb⟩ := hl
  obtain ⟨a,ha⟩ := hp.pigeonhole d h
  exact (add_le_add_right (mul_le_mul_of_nonneg_left ha (slope_nonneg Fintype.card_pos)) D).trans
    ((hp.column a).trans (budget_iff.mp hb a))

end

end Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
