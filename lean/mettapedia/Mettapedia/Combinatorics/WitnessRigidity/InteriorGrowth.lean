import Mettapedia.Combinatorics.WitnessRigidity.InteriorUnstable

/-!
# Each live restriction increases the rank of the products
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


theorem growth (p : Pivot f Y) (h : Visible f Y) (big : 4 ≤ Y.card)
    (inc : V ≤ residualSpace f Y) (hi : i ∈ Y) (pos : 0 < countAt V i) :
    countAt V i < countAt (products Y V) i := by
  have sub : V.map (cut F i true) ≤ (products Y V).map (cut F i true) := by
    rintro _ ⟨u,hu,rfl⟩
    refine ⟨_,product_mem hi hu,?_⟩
    ext x; by_cases e : onSide i true x <;> simp [cut_apply,e]
  by_contra! no
  have e := Submodule.eq_of_le_of_finrank_le sub no
  apply unstable p h big inc hi pos
  rintro j hj _ ⟨u,hu,rfl⟩
  rw [cut_comm,e]
  exact ⟨_,product_mem hj hu,rfl⟩

theorem positive_bit (pos : 0 < finrank F (seen Y V)) :
    ∃ i ∈ Y, 0 < countAt V i := by
  obtain ⟨_,⟨u,hu,rfl⟩,v⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.finrank_eq_zero.mpr pos.ne')
  obtain ⟨x,nx⟩ : ∃ x, outside Y u x ≠ 0 := by
    by_contra! h
    exact v (funext h)
  obtain ⟨n,hx⟩ := keep_ne.mp nx
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr n
  obtain ⟨ix,iy⟩ := mem_inter.mp hi
  refine ⟨i,iy,Nat.pos_of_ne_zero (fun e => ?_)⟩
  have mem : cut F i true u ∈ V.map (cut F i true) := ⟨_,hu,rfl⟩
  rw [Submodule.finrank_eq_zero.mp e,Submodule.mem_bot] at mem
  exact hx (by simpa [cut_apply,onSide,ix] using congrFun mem x)

theorem at_least_two (p : Pivot f Y) (h : Visible f Y) (big : 4 ≤ Y.card)
    (inc : V ≤ residualSpace f Y) (pos : 0 < finrank F (seen Y V)) :
    2 ≤ finrank F (products Y V) := by
  obtain ⟨i,hi,d⟩ := positive_bit pos
  have v := growth p h big inc hi d
  exact le_trans (show 2 ≤ countAt (products Y V) i by omega) (Submodule.finrank_map_le ..)

theorem lost_products (p : Pivot f Y) (h : Visible f Y) (big : 4 ≤ Y.card)
    (inc : V ≤ residualSpace f Y)
    (more : countAt V i < finrank F (seen Y V)) :
    2 ≤ finrank F (lost (products Y V) i true) := by
  let L := lost V i true
  have a : 0 < finrank F (seen Y L) := by
    have d := rank_nullity L (outside Y)
    have z := rank_nullity V (outside Y)
    have v := rank_nullity V (cut F i true)
    have t : finrank F (hidden Y L) ≤ finrank F (hidden Y V) :=
      Submodule.finrank_mono (inf_le_inf_right _ inf_le_left)
    unfold countAt seen at *
    unfold hidden L lost at *
    omega
  apply le_trans (at_least_two p h big (V := L) (inf_le_left.trans inc) a)
  apply Submodule.finrank_mono
  apply iSup_le
  intro j
  apply iSup_le
  intro hj
  rintro _ ⟨u,hu,rfl⟩
  refine ⟨product_mem hj hu.1,LinearMap.mem_ker.mpr ?_⟩
  rw [cut_comm,LinearMap.mem_ker.mp hu.2,map_zero]

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
