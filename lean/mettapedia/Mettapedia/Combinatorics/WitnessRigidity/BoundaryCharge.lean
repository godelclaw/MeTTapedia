import Mettapedia.Combinatorics.WitnessRigidity.BoundaryAverage

/-!
# Measuring the excess in quarters of the minimum

A residual contributes to the second term when its order does not
drop at all. The third term counts residuals gaining another order.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


def charge (n w : ℕ) : ℚ := 4 * (w : ℚ) / 2^n - 4
def tariff (r : ℕ) : ℚ := 4 * price r

noncomputable def rank (f : Finset ι → F) (Y : Finset ι) :=
  finrank F (residualSpace f Y)
noncomputable def high (f : Finset ι → F) (Y : Finset ι) :=
  finrank F (level (residualSpace f Y) Y.card)
noncomputable def deeper (f : Finset ι → F) (Y : Finset ι) :=
  finrank F (level (residualSpace f Y) (Y.card+1))

theorem charge_le {x : ℚ} : x ≤ charge n m ↔ (x+4) * 2^n ≤ 4 * (m:ℚ) := by
  rw [charge,le_sub_iff_add_le,le_div_iff₀ (by positivity : 0 < (2:ℚ)^n)]

theorem charge_eq {x : ℚ} : charge n m = x ↔ 4 * (m:ℚ) = (x+4) * 2^n := by
  rw [charge,sub_eq_iff_eq_add,div_eq_iff (by positivity : (2:ℚ)^n ≠ 0)]

theorem charge_order : charge n m < 4 ↔ m < 2 * 2^n := by
  rw [← not_le,charge_le,not_le]
  have e : (m:ℚ) < 2 * 2^n ↔ m < 2 * 2^n := by norm_cast
  rw [← e]
  constructor <;> intro h <;> linarith

theorem charge_zero : charge n m = 0 ↔ m = 2^n := by
  rw [charge_eq,zero_add,mul_right_inj' (by norm_num : (4:ℚ) ≠ 0)]
  norm_cast

theorem charge_four : charge n m = 4 ↔ m = 2*2^n := by
  rw [charge_eq]
  have e : (m:ℚ) = 2 * 2^n ↔ m = 2 * 2^n := by norm_cast
  rw [← e]
  constructor <;> intro h <;> linarith

theorem charge_split (f : Finset ι → F) (hi : i ∉ Y) (b : Bool) :
    charge Y.card (weight (cut F i b f)) + charge Y.card (weight (cut F i (!b) f)) =
      2 * charge (insert i Y).card (weight f) := by
  rw [card_insert_of_notMem hi,← split i b f]
  simp only [charge,pow_succ,Nat.cast_add]
  ring

theorem tariff_small (h : r ≤ 3) : tariff r = r := by
  rw [tariff,price_small h]
  ring

theorem tariff_mono : Monotone tariff := fun _ _ h =>
  mul_le_mul_of_nonneg_left (price_mono h) (by norm_num)

theorem tariff_lt (r : ℕ) : tariff r < 4 := by unfold tariff; linarith [price_lt r]

theorem tariff_step (h : 2 ≤ r) : 2*tariff (r+1) = 4+tariff r := by
  unfold tariff
  linarith [price_step h]

theorem pays_charge (a : Pays r s n m) : 2^s * tariff r ≤ charge n m := by
  rw [charge_le,tariff]
  unfold Pays at a
  linarith

theorem basic (p : Pivot f Y) :
    tariff (rank f Y) ≤ charge Y.card (weight f) := by
  have v := full f Y
  simpa only [rank,pow_zero,one_mul] using pays_charge (v.uniform p (j := 0) (v.order p))

theorem high_le (f : Finset ι → F) (Y : Finset ι) : high f Y ≤ rank f Y :=
  Submodule.finrank_mono (level_le ..)

theorem deeper_le (f : Finset ι → F) (Y : Finset ι) : deeper f Y ≤ high f Y :=
  Submodule.finrank_mono (level_mono _ (Nat.le_succ _))

theorem filtered (p : Pivot f Y) (r3 : rank f Y ≤ 3) :
    ((rank f Y + high f Y + 2 * deeper f Y : ℕ) : ℚ) ≤ charge Y.card (weight f) := by
  rw [charge_le]
  have e : ((cost (residualSpace f Y) Y.card:ℚ)+4)*2^Y.card ≤ 4*weight f := by
    exact_mod_cast (full f Y).bound p r3
  apply le_trans _ e
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  gcongr
  exact Nat.le_add_right ..

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
