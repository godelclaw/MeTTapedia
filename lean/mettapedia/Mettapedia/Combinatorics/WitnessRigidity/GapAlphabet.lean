import Mettapedia.Combinatorics.WitnessRigidity.GapSelection

/-!
# Alphabet size for a graph of bounded degree
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RereadGap
open Finset CrossRead CrossMass
open scoped Classical

noncomputable section


variable {A : Type*} [Fintype A] {n t E D K : ℕ}

theorem choose_cost (he : 0 < E) (hn : Fintype.card A ≤ 2*E*t) :
    (Fintype.card A).choose t ≤ (8*E)^t := by
  have hc : (Fintype.card A).choose t ≤ (ball A t).card := by
    rw [← card_univ,← card_powersetCard]
    exact card_le_card fun _ h => mem_ball.mpr (mem_powersetCard.mp h).2.le
  refine hc.trans ?_
  have he' : (1:ℝ) ≤ E := by exact_mod_cast he
  have hr : ((4:ℝ)*E)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hu := volume_weight (J := A) (by positivity) hr t
  rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hu
  have h₀ : (1+((4:ℝ)*E)⁻¹)^Fintype.card A ≤ 2^t := by
    refine (pow_le_pow_right₀ (by simp) hn).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (volume_step he) _
  have hx : ((ball A t).card : ℝ) ≤ (8*E)^t := by
    refine hu.trans ((mul_le_mul_of_nonneg_right h₀ (by positivity)).trans_eq ?_)
    rw [← mul_pow]
    ring
  exact_mod_cast hx

def shortWidth (D : ℕ) := Nat.clog 2 (800 * gapDenominator D)

theorem bit_capacity (b : ℕ) : b ≤ Fintype.card (Bits (Fin (Nat.clog 2 b))) := by
  simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  exact Nat.le_pow_clog (by decide) _

theorem short_budget (hM : Fintype.card A ≤ 100 * n)
    (hk : K ≤ 2^(n / gapDenominator D)) :
    (Fintype.card A).choose (n / gapDenominator D + 1) * K <
      Fintype.card (Bits (Fin (shortWidth D))) ^ (n / gapDenominator D + 1) := by
  let E := gapDenominator D
  let t := n/E + 1
  have he : 0 < E := by unfold E gapDenominator; omega
  have hn : n < E * t := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul he).mp (Nat.lt_succ_self _)
  have hh : Fintype.card A ≤ 2*(50*E)*t := by
    rw [show 2*(50*E)*t = 100*(E*t) by ring]
    omega
  have hu : 800 * E ≤ Fintype.card (Bits (Fin (shortWidth D))) :=
    bit_capacity (800 * E)
  have hp : K < 2^t := lt_of_le_of_lt hk (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left hu t)
  calc
    _ ≤ (8*(50*E))^t * K := Nat.mul_le_mul_right _ (choose_cost (by positivity) hh)
    _ < (8*(50*E))^t * 2^t := Nat.mul_lt_mul_of_pos_left hp (by positivity)
    _ = _ := by rw [← mul_pow]; ring

end

end Mettapedia.Combinatorics.WitnessRigidity.RereadGap
