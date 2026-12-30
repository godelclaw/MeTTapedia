import Mettapedia.Combinatorics.WitnessRigidity.WalkMixResidue

/-!
# Every residue occurs, and no residue has much more than average mass
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WalkMix
open Finset CrossRead
open scoped Classical

noncomputable section

variable {p : ℕ} [NeZero p]

theorem deviation (i : ZMod p) :
    (p:ℚ) * smooth start i - 1 ≤ 1 / (p:ℚ)^2 ∧
    1 - (p:ℚ) * smooth start i ≤ 1 / (p:ℚ)^2 := by
  have hp : (0:ℚ) < p := by exact_mod_cast (NeZero.pos p)
  have he : (p:ℚ) * (p * (1 / (p:ℚ)^4)) = 1 / (p:ℚ)^2 := by field_simp
  have ha := sum_le_sum (s := (univ : Finset (ZMod p))) fun j _ =>
    spread start (energy_start p).le i j
  have hb := sum_le_sum (s := (univ : Finset (ZMod p))) fun j _ =>
    spread start (energy_start p).le j i
  simp only [sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_start,he] at ha hb
  exact ⟨ha,hb⟩

theorem atom (i : ZMod p) :
    (p:ℚ) * (bin (steps p) i).card ≤ (1 + 1/(p:ℚ)^2) * 2^steps p := by
  rw [law,mul_left_comm,mul_comm (1 + _)]
  exact mul_le_mul_of_nonneg_left (by linarith [(deviation i).1] :
    (p:ℚ) * smooth start i ≤ 1 + 1/(p:ℚ)^2) (by positivity)

theorem occurs (hp : 1 < p) (i : ZMod p) : ∃ x : Bits (Fin (steps p)), residue p x = i := by
  have ha : (1:ℚ) < p := by exact_mod_cast hp
  have hb : 1 / (p:ℚ)^2 < 1 := by rw [div_lt_iff₀ (by positivity)];nlinarith
  have hc : 0 < (p:ℚ) * smooth start i := by linarith [(deviation i).2]
  have hd : 0 < smooth start i := pos_of_mul_pos_right hc (by positivity)
  have hh : 0 < (bin (steps p) i).card := by
    apply Nat.cast_pos (α := ℚ) |>.mp
    rw [law]
    exact mul_pos (by positivity) hd
  obtain ⟨x,hx⟩ := card_pos.mp hh
  exact ⟨x,(mem_filter.mp hx).2⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.WalkMix
