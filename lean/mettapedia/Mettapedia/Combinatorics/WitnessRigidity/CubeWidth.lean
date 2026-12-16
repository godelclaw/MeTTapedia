import Mettapedia.Combinatorics.WitnessRigidity.OrderOptimal

/-!
# At minimum support the exact width counts split labels

Each active label present on both sides contributes a factor two.
The optimal order is obtained by keeping each block of copies together.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq J]
  {D : CopyMap ι J} {M H B : Finset J} {o : ι → ℕ} {a : F}
  {j : J} {i : ι} {r n : ℕ}

variable {K : Type*} [Field K] {T S : Finset J}

omit [Fintype ι] [DecidableEq ι] in
theorem width_zero (M T S : Finset J) :
    ternaryWidth M ∅ T S 0 = 2^(M ∩ (T ∩ S)).card := by
  apply le_antisymm
  · simpa using ternaryWidth.upper M ∅ T S 0
  · rw [← card_powerset]
    apply card_le_card_of_surjOn Prod.fst
    intro z hz
    have hm : z ⊆ M := (mem_powerset.mp hz).trans inter_subset_left
    have ht : z ⊆ T ∩ S := (mem_powerset.mp hz).trans inter_subset_right
    have hs : z ∈ fibre M (checks ∅) 0 :=
      mem_filter.mpr ⟨mem_powerset.mpr hm,by simp [checks,bit]⟩
    exact ⟨_,mem_image_of_mem (overlapKey T S (checks ∅)) hs,inter_eq_left.mpr ht⟩

theorem cube_cut (hd : D.Covers M) :
    FactorsAcross (Fin r) (before o n) (before o n)ᶜ (truth K (M.powerset.image D.out)) ↔
      2^(M ∩ (seen D o n ∩ remaining D o n)).card ≤ r := by
  rw [← slice_empty,hd.cut_iff,width_zero]

def cubeCost (D : CopyMap ι J) (M : Finset J) := if repeated D M = ∅ then 1 else 2

theorem cube_lower (hd : D.Covers M)
    (h : LinearWidth (truth K (M.powerset.image D.out)) r) : cubeCost D M ≤ r := by
  obtain ⟨o,ho,h⟩ := h
  unfold cubeCost
  split
  · exact (Nat.two_pow_pos _).trans_le ((cube_cut hd).mp (h 0))
  · rename_i hn
    obtain ⟨n,j,hj,hl,hr,_⟩ := repeated_cut hd (Subset.refl _) ho
      (r := 0) (by simpa using card_pos.mpr (nonempty_iff_ne_empty.mpr hn))
    have ht : 1 ≤ (M ∩ (seen D o n ∩ remaining D o n)).card :=
      card_pos.mpr ⟨j,mem_inter.mpr ⟨hj,mem_inter.mpr ⟨hl,hr⟩⟩⟩
    exact (Nat.pow_le_pow_right (n := 2) (by decide) ht).trans ((cube_cut hd).mp (h n))

theorem cube_width_iff [Fintype J] (hd : D.Covers M) :
    LinearWidth (truth K (M.powerset.image D.out)) r ↔ cubeCost D M ≤ r := by
  refine ⟨cube_lower hd,fun h => ?_⟩
  obtain ⟨o,ho⟩ := grouped_exists D (fun _ => 0)
  refine ⟨o,ho.inj,fun n => (cube_cut hd).mpr (le_trans ?_ h)⟩
  unfold cubeCost
  split
  · rename_i he
    have hz : M ∩ (seen D o n ∩ remaining D o n) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨hj,hr⟩ := mem_inter.mp hj
      obtain ⟨hl,hr⟩ := mem_inter.mp hr
      have := shared_repeated hj hl hr
      simp [he] at this
    simp [hz]
  · exact Nat.pow_le_pow_right (n := 2) (j := 1) (by decide)
      ((card_le_card inter_subset_right).trans (ho.one n))

end Mettapedia.Combinatorics.WitnessRigidity
