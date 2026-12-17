import Mettapedia.Combinatorics.WitnessRigidity.BoundaryCharge

/-!
# Prices on subspaces and losses at a split
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


theorem capped (p : Pivot f Y) (small : high f Y ≤ 3) :
    ((min 3 (rank f Y) + high f Y + 2 * deeper f Y : ℕ) : ℚ) ≤
    charge Y.card (weight f) := by
  obtain ⟨W,le,inc,sz⟩ := extend_dimension (level_le (residualSpace f Y) Y.card)
    (le_min small (high_le f Y)) (min_le_right ..)
  have hw : Family f Y W := fun u hu => full f Y _ (inc hu)
  have l : high f Y ≤ finrank F (level W Y.card) :=
    Submodule.finrank_mono (le_inf le inf_le_right)
  have q : deeper f Y ≤ finrank F (level W (Y.card+1)) :=
    Submodule.finrank_mono (le_inf ((level_mono _ (Nat.le_succ _)).trans le) inf_le_right)
  rw [charge_le]
  have e : ((cost W Y.card:ℚ)+4)*2^Y.card ≤ 4*weight f := by
    exact_mod_cast hw.bound p (sz.le.trans (min_le_left ..))
  apply le_trans _ e
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have z : min 3 (rank f Y) + high f Y + 2 * deeper f Y ≤ cost W Y.card := by
    unfold cost
    omega
  gcongr

theorem at_high (p : Pivot f Y) : 2 * tariff (high f Y) ≤ charge Y.card (weight f) := by
  have v : Family f Y (level (residualSpace f Y) Y.card) := fun u hu => full f Y u hu.1
  simpa only [high,pow_one] using pays_charge (v.uniform p (j := 1)
    (by rw [Nat.add_sub_cancel]; exact inf_le_right))

theorem no_high (p : Pivot f Y) (low : charge Y.card (weight f) = tariff (rank f Y)) :
    high f Y = 0 := by
  have o := at_high p
  have t := tariff_lt (rank f Y)
  rw [low] at o
  have h : high f Y < 2 := by
    by_contra! no
    have := tariff_mono no
    rw [tariff_small (by decide)] at this
    norm_num at this
    linarith
  have e := capped p (by omega)
  rw [low] at e
  by_cases sm : rank f Y ≤ 3
  · rw [min_eq_right sm,tariff_small sm] at e
    norm_cast at e
    omega
  rw [min_eq_left (by omega)] at e
  have z := e.trans_lt t
  norm_cast at z
  omega

theorem child_rank (p : Pivot f (insert i Y)) (hi : i ∉ Y) (b : Bool) :
    rank (cut F i b f) Y + loss (residualSpace f (insert i Y)) i b = rank f (insert i Y) := by
  unfold rank
  rw [← residual_cut p hi]
  exact count ..

theorem loss_le (p : Pivot f (insert i Y)) (hi : i ∉ Y) (b : Bool) :
    loss (residualSpace f (insert i Y)) i b ≤ high (cut F i (!b) f) Y := by
  rw [high,← residual_cut p hi]
  apply Submodule.finrank_mono
  have o := (full f _).order p
  rw [card_insert_of_notMem hi,Nat.add_sub_cancel] at o
  simpa only [Bool.not_not] using retained le_rfl o i (!b)

theorem lost_le (p : Pivot f (insert i Y)) (hi : i ∉ Y) (b : Bool) :
    rank f (insert i Y) ≤ rank (cut F i b f) Y + high (cut F i (!b) f) Y := by
  rw [← child_rank p hi b]
  exact Nat.add_le_add_left (loss_le p hi b) _

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
