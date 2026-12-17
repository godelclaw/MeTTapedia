import Mettapedia.Combinatorics.WitnessRigidity.InteriorWindow

/-!
# Rank at most four throughout the open interval
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


theorem sparse_of_large (a : Window f (n+1)) (h : Narrow f n)
    (big : 1+(n+1)+5 ≤ finrank F (readings f)) : SparseOnes f n := by
  intro i
  have sm := h i
  by_cases z : 0 < weight (cut F i true f)
  · obtain ⟨Y,hi,e,p⟩ := pivot_of_side a.1 z (by omega)
    subst n
    have t : 5 ≤ rank f (insert i Y) := by
      rw [dimension p,card_insert_of_notMem hi] at big
      unfold rank
      omega
    have x := branch_pivot p hi true
    have y := branch_pivot p hi (!true)
    have r : rank (cut F i true f) Y ≤ 2 := rank_bound x sm
    have d := basic x
    rw [tariff_small (by omega)] at d
    have b := lost_le p hi true
    have u := charge_split f hi true
    have v := charge_order.mpr (show weight f < 2 * 2^(insert i Y).card by
      rw [card_insert_of_notMem hi]; exact a.2.1)
    have q := at_high y
    simp only [Bool.not_true] at u q
    have w : rank (cut F i true f) Y = 0 := by
      have l := tariff_mono (show 3 ≤ high (cut F i (!true) f) Y by omega)
      rw [tariff_small (by decide)] at l
      norm_num at l
      have two : (rank (cut F i true f) Y : ℚ) < 2 := by linarith
      norm_cast at two
      have k := tariff_mono (show 4 ≤ high (cut F i (!true) f) Y by omega)
      rw [tariff,price_eq (by decide)] at k
      norm_num at k
      have one : (rank (cut F i true f) Y : ℚ) < 1 := by linarith
      norm_cast at one
      omega
    apply volume z
    rw [dimension x]
    unfold rank at w
    omega
  omega

theorem reduced_rank (a : Window f (n+1)) (h : Narrow f n)
    (signs : SignCode.Checks (SignCode.library f) (SignCode.target f))
    (p : Pivot f Y) (e : Y.card = n+1) : rank f Y = 4 := by
  refine le_antisymm ?_ (a.extra p e)
  by_contra! no
  have s := sparse_of_large a h (by
    rw [dimension p,e]; unfold rank at no; omega)
  have := a.large
  exact a.2.1.not_ge (sparse_gap a.1 (by omega) s signs this.2)

theorem low_branch (h : Narrow f n) (p : Pivot f Y) (e : Y.card = n+1)
    (hi : i ∈ Y) : finrank F ((residualSpace f Y).map (cut F i true)) ≤ 2 := by
  have d := h i
  obtain ⟨Z,hz,rfl⟩ : ∃ Z, i ∉ Z ∧ Y = insert i Z :=
    ⟨Y.erase i,notMem_erase _ _,(insert_erase hi).symm⟩
  rw [card_insert_of_notMem hz] at e
  rw [← Nat.succ.inj e] at d
  rw [residual_cut p hz]
  exact rank_bound (branch_pivot p hz _) d

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
