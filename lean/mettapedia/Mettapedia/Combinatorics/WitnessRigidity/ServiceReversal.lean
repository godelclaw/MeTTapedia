import Mettapedia.Combinatorics.WitnessRigidity.ServiceTilts

/-!
# A pooled capacity reverses the local ranking at exponential speed
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ServiceChoice
open Finset Service SpliceMasks Isolation
open scoped Classical BigOperators

noncomputable section


def share (M : Rule 3) (n : ℕ) := pooled (load M) 999 n / 19683^n

theorem pure_separated : Separated pureB := const_separated _

theorem load_nonneg (M : Rule 3) (x : Word) : 0 ≤ load M x :=
  prod_nonneg fun _ _ => (W_pos _ _).le

theorem share_range {M : Rule 3} (h : Separated M) (n : ℕ) :
    0 ≤ share M n ∧ share M n ≤ 1 := by
  obtain ⟨hl,hu⟩ := pooled_bounds (load_nonneg M) (show (0 : ℚ) ≤ 999 by norm_num) n
  rw [load_total h] at hu
  exact ⟨div_nonneg hl (by positivity), (div_le_one (by positivity)).mpr hu⟩

theorem cyclic_share (n : ℕ) : share cyclic n ≤ (7289113214/7290000000)^n := by
  have he := pooled_upper (load_nonneg cyclic) (f := fun z => upperTilt (load cyclic z))
    upperTilt_positive (by norm_num : (0 : ℚ) ≤ 999) 127 upperTilt_powers n
  rw [upperTilt_mass,mul_pow,mul_comm] at he
  exact (div_le_iff₀ (by positivity)).mpr he

theorem pure_share (n : ℕ) : 1 - share pureB n ≤ (7289892223/7290000000)^n := by
  have he := pooled_lower (load_nonneg pureB) (f := fun z => lowerTilt (load pureB z))
    lowerTilt_positive (by norm_num : (0 : ℚ) < 999) (by decide : 128 ≠ 0) lowerTilt_powers n
  rw [load_total pure_separated,lowerTilt_mass,mul_pow,mul_comm] at he
  unfold share
  rw [← div_self (show (19683 : ℚ)^n ≠ 0 by positivity),← sub_div]
  exact (div_le_iff₀ (by positivity)).mpr he

theorem pooled_reversal {ε : ℚ} (hε : 0 < ε) :
    ∃ b : ℕ, ∀ n ≥ b, share cyclic n < ε ∧ 1 - ε < share pureB n := by
  obtain ⟨b,hb⟩ := exists_pow_lt_of_lt_one hε
    (by norm_num : (7289892223:ℚ)/7290000000 < 1)
  refine ⟨b,fun n hn => ?_⟩
  have ht := lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤
    7289892223/7290000000) (by norm_num) hn) hb
  refine ⟨lt_of_le_of_lt ((cyclic_share n).trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num) n)) ht,?_⟩
  linarith only [(pure_share n).trans_lt ht]

theorem first_round : share pureB 1 < share cyclic 1 := by
  have he (M : Rule 3) : pooled (load M) 999 1 = ∑ z, min (load M z) 999 := by
    unfold pooled
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Word).symm]
    simp
  rw [share,share,he,he,pure_histogram (fun z => min z 999),cyclic_histogram (fun z => min z 999)]
  norm_num

end

end Mettapedia.Combinatorics.WitnessRigidity.ServiceChoice
