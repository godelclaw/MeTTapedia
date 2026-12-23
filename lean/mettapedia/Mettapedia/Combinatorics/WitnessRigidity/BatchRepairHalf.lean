import Mettapedia.Combinatorics.WitnessRigidity.BatchRepairDelay

/-!
# One permissible error lets an entire half advance by successive powers of two
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BatchRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}


theorem difference (i : ℕ) : finish (i+1) - delay finish (i+1) = 2^i := by
  change 2^(i+1) - (2:ℤ)^i = 2^i
  rw [pow_succ]
  ring

theorem delayed_dist (n : ℕ) : distance₁ n (delay finish) finish = 2^n := by
  induction n with
  | zero => simp [distance₁,delay,finish]
  | succ n ih =>
    rw [next,difference,ih,pow_succ _ n]
    have he : ((2:ℤ)^n).natAbs = 2^n := by simp
    omega

theorem halfway (n : ℕ) : Safe (n+1) 1 (delay finish) := by
  refine ⟨?_,?_,by change 0 ≤ (0:ℤ) ∧ (0:ℤ) ≤ 1; decide⟩
  · rw [delay_bill,(clean n).2]
    decide
  rintro (_|i) hi
  · decide
  simp [drift,delay,finish,pow_succ,mul_comm]

theorem half (n : ℕ) : Relation.TransGen (Early (n+1) (2^n)) 0 (delay finish) := by
  induction n with
  | zero =>
    have hh : Safe 1 1 0 :=
      ⟨(clean _).1.trans_le (by decide),fun i _ => by simp [drift],by decide⟩
    refine .single ⟨⟨hh,halfway _,?_,?_,fun h => False.elim (h rfl)⟩,rfl,rfl⟩
    · rintro (_|i) _
      · exact le_rfl
      exact show (0:ℤ) ≤ 2^i by positivity
    rw [next]
    simp [distance₁,delay,finish]
  | succ n ih =>
    have h := push ih (b := 2^(n+1)) (by rw [pow_succ]; omega)
    rw [delay_zero] at h
    refine h.tail ⟨⟨delay_safe (halfway _) rfl,halfway _,?_,?_,fun h =>
      False.elim (h rfl)⟩,rfl,rfl⟩
    · rintro (_|_|i) _
      · exact le_rfl
      · decide
      have hh := difference i
      have hl : (0:ℤ) ≤ 2^i := by positivity
      change delay finish (i+1) ≤ finish (i+1)
      omega
    rw [prepend]
    change ((0:ℤ)-0).natAbs + distance₁ (n+1) (delay finish) finish ≤ _
    rw [delayed_dist]
    simp

end Mettapedia.Combinatorics.WitnessRigidity.BatchRepair
