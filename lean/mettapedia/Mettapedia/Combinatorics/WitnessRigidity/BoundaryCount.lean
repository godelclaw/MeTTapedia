import Mettapedia.Combinatorics.WitnessRigidity.BoundaryCross

/-!
# Counting the sum and intersection of the two kernels
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


theorem supported_zero (p : Pivot f (insert i Y)) (hi : i ∉ Y)
    (w : Tight (cut F i b f) Y.card s) (a : u ∈ residualSpace f (insert i Y))
    (z : cut F i (!b) u = 0) : u = 0 := by
  have t := w.full_other p hi
  have q := child_rank p hi (!b)
  rw [t] at q
  have eq := Submodule.finrank_eq_zero.mp (show loss (residualSpace f (insert i Y)) i (!b) = 0 by omega)
  have e : u ∈ lost (residualSpace f (insert i Y)) i (!b) := ⟨a,LinearMap.mem_ker.mpr z⟩
  unfold lost at e
  rw [eq] at e
  exact e

theorem no_overlap (p : Pivot f (insert i (insert j Y))) (hi : i ∉ insert j Y) (hj : j ∉ Y)
    (w : Tight (cut F j c f) (insert i Y).card t)
    (lt : charge Y.card (weight (box i j b (!c) f)) < 4) :
    let V := residualSpace f (insert i (insert j Y))
    finrank F ↥(lost V i b ⊔ lost V j c) ≤ high (box i j (!b) (!c) f) Y := by
  intro V
  have o : V ≤ vanishing ι F (Y.card+1) := by
    have d := (full f _).order p
    rwa [card_insert_of_notMem hi,card_insert_of_notMem hj,Nat.add_sub_cancel] at d
  have e := Submodule.finrank_mono (kern_map o i j b c)
  change _ ≤ finrank F (level (V.map (box i j (!b) (!c))) _) at e
  have v := rank_nullity (lost V i b ⊔ lost V j c) (box i j (!b) (!c))
  have z : (lost V i b ⊔ lost V j c) ⊓ LinearMap.ker (box i j (!b) (!c)) = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr ?_
    rintro u ⟨hu,zu⟩
    have mem : u ∈ V := (kern_sum V i j b c hu).1
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hu
    have d := LinearMap.mem_ker.mp zu
    have r := no_cross p hi hj hx hy d lt
    rw [box_apply,cut_comm] at d r
    rw [insert_comm] at p
    unfold V at mem
    rw [insert_comm] at mem
    have jj : j ∉ insert i Y := by simp only [mem_insert] at hi ⊢; grind
    refine supported_zero p jj w mem ?_
    rw [← alive d,Bool.not_not,r]
  rw [z,Submodule.finrank_eq_zero.mpr rfl,add_zero] at v
  rw [← v,high,← rectangle p hi hj]
  exact e

theorem corner_count (p : Pivot f (insert i (insert j Y))) (hi : i ∉ insert j Y) (hj : j ∉ Y)
    (w : Tight (cut F j c f) (insert i Y).card t)
    (x : Tight (cut F i b f) (insert j Y).card s)
    (r4 : rank f (insert i (insert j Y)) = 4) :
    ∃ k l : ℕ, k+l+s+t = 8 ∧ k + rank (box i j b c f) Y ≤ 4 ∧
      l ≤ deeper (box i j (!b) (!c) f) Y ∧
      (charge Y.card (weight (box i j b (!c) f)) < 4 → k ≤ high (box i j (!b) (!c) f) Y) := by
  let V := residualSpace f (insert i (insert j Y))
  let L := lost V i b
  let H := lost V j c
  have o : V ≤ vanishing ι F (Y.card+1) := by
    have d := (full f _).order p
    rwa [card_insert_of_notMem hi,card_insert_of_notMem hj,Nat.add_sub_cancel] at d
  refine ⟨finrank F ↥(L ⊔ H),finrank F ↥(L ⊓ H),?_,?_,?_,no_overlap p hi hj w⟩
  · have a := child_rank p hi b
    rw [x.rank_eq (branch_pivot p hi b) rfl,r4] at a
    change s + finrank F L = 4 at a
    have e : t + finrank F H = 4 := by
      unfold H V
      rw [insert_comm] at p r4 ⊢
      have jj : j ∉ insert i Y := by simp only [mem_insert] at hi ⊢; grind
      exact (congrArg (· + loss _ j c) (w.rank_eq (branch_pivot p jj c) rfl).symm).trans
        ((child_rank p jj c).trans r4)
    rw [Submodule.finrank_sup_add_finrank_inf_eq]
    omega
  · have l := Submodule.finrank_mono (kern_sum V i j b c)
    have a := rank_nullity V (box i j b c)
    rw [rank,← rectangle p hi hj]
    change finrank F ↥(L ⊔ H) + finrank F (V.map _) ≤ 4
    change finrank F V = 4 at r4
    unfold L H
    omega
  rw [deeper,← rectangle p hi hj]
  exact Submodule.finrank_mono (kern_inf o i j b c)

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
