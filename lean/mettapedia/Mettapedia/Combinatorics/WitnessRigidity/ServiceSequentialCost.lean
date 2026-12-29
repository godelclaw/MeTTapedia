import Mettapedia.Combinatorics.WitnessRigidity.ServiceValue

/-!
# Exact optimum with arbitrary sequential access on the three-site menu
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ServiceChoice
open Finset Service SpliceMasks Isolation
open scoped Classical BigOperators

noncomputable section


def V : ℕ → ℚ → ℚ
  | 0, p => max (p-999) 0
  | n+1, p => min (V n (p*3) + V n (p*12) + V n (p*12))
                  (V n (p*6) + V n (p*6) + V n (p*15))

theorem bellman : Bellman W 999 V := by
  refine ⟨fun _ => rfl,?_,?_⟩
  · intro n p c
    cases c
    · simpa only [V,Fin.sum_univ_three,W_zero,W_one,W_two,↓reduceIte,Bool.false_eq_true]
        using min_le_left (V n (p*3) + V n (p*12) + V n (p*12))
          (V n (p*6) + V n (p*6) + V n (p*15))
    simpa only [V,Fin.sum_univ_three,W_zero,W_one,W_two,↓reduceIte]
      using min_le_right (V n (p*3) + V n (p*12) + V n (p*12))
        (V n (p*6) + V n (p*6) + V n (p*15))
  intro n p
  rcases le_total (V n (p*3) + V n (p*12) + V n (p*12))
      (V n (p*6) + V n (p*6) + V n (p*15)) with h|h
  · exact ⟨false,by rw [V,min_eq_left h,Fin.sum_univ_three]; rfl⟩
  exact ⟨true,by rw [V,min_eq_right h,Fin.sum_univ_three]; rfl⟩

def table : ℕ → ℕ → ℕ
  | 0, p => p-999
  | n+1, p => min (table n (p*3) + table n (p*12) + table n (p*12))
                  (table n (p*6) + table n (p*6) + table n (p*15))

theorem V_nat (n p : ℕ) : V n p = table n p := by
  revert p
  induction n with
  | zero =>
    intro p
    change max ((p:ℚ) - 999) 0 = ((p-999 : ℕ) : ℚ)
    rcases le_total p 999 with h|h
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_right]
      exact sub_nonpos.mpr (by exact_mod_cast h)
    rw [Nat.cast_sub h,max_eq_left]
    · norm_num
    exact sub_nonneg.mpr (by exact_mod_cast h)
  | succ n ih =>
    intro p
    change min (V n (p*3) + V n (p*12) + V n (p*12))
      (V n (p*6) + V n (p*6) + V n (p*15)) =
      (min (table n (p*3) + table n (p*12) + table n (p*12))
        (table n (p*6) + table n (p*6) + table n (p*15)) : ℕ)
    simp only [Nat.cast_min,Nat.cast_add,← ih,Nat.cast_mul, Nat.cast_ofNat]

theorem V_three : V 3 1 = 3402 := by
  simpa using (V_nat 3 1).trans (congrArg (fun x : ℕ => (x : ℚ))
    (show table 3 1 = 3402 by decide))

theorem sequential_cost (a : Fin 3 → Symbol) :
    (∃ M, Sequential M univ a ∧ bill W M 999 = 3402) ∧
      ∀ M, Sequential M univ a → 3402 ≤ bill W M 999 := by
  simpa only [V_three] using bellman.optimum a

end

end Mettapedia.Combinatorics.WitnessRigidity.ServiceChoice
