import Mettapedia.Combinatorics.WitnessRigidity.BitRestriction

/-!
# Restricting minimal tables and observed coordinates

Restricting a minimum table to a cell gives either zero or another
minimum table. This excludes a cell size of three, even on sets of
coordinates unrelated to a pivot.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Filtration

open Module

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  {f g : Finset ι → K} {Y y x : Finset ι} {i : ι} {b : Bool} {m r : ℕ}
  {U V : Submodule K (Finset ι → K)} {S : Finset (Finset ι)}

/-- Restricting along one of the tested bits simply selects the
corresponding observation of the original table. -/
theorem cut_face (f : Finset ι → K) (hi : i ∉ Y) (b : Bool) (y : Finset ι) :
    face (cut K i b f) Y y =
      if i ∈ y then 0 else face f (insert i Y) (if b then insert i y else y) := by
  by_cases hy : i ∈ y
  · rw [ite_eq_left hy]
    exact face_zero_outside _ (fun h => hi (h hy))
  rw [ite_eq_right hy]
  unfold face
  rw [sum_filter,sum_filter]
  apply sum_congr rfl
  intro x _
  have hn : i ∉ x ∩ Y := fun h => hi (mem_inter.mp h).2
  have e : insert i (x ∩ Y) = insert i y ↔ x ∩ Y = y :=
    ⟨fun h => by simpa only [erase_insert hn,erase_insert hy] using congrArg (·.erase i) h,
      fun h => congrArg _ h⟩
  have a : insert i (x ∩ Y) ≠ y := fun h => hy (h ▸ mem_insert_self ..)
  have c : x ∩ Y ≠ insert i y := fun h => hn (h.symm ▸ mem_insert_self ..)
  cases b <;> by_cases hx : i ∈ x <;>
    simp [cut_apply,onSide,hx,inter_insert_of_mem,inter_insert_of_notMem,e,a,c]

theorem branch_pivot (p : Pivot f (insert i Y)) (hi : i ∉ Y) (b : Bool) :
    Pivot (cut K i b f) Y := by
  refine ⟨?_,?_⟩
  · simpa only [card_insert_of_notMem hi,Nat.add_sub_cancel] using order p.lower i b
  rw [cut_face f hi,ite_eq_right (notMem_empty _)]
  exact p.face_ne (by cases b <;> simp)

theorem minimum_cut [DecidableEq K] (h : Vanishes f m) (min : weight f = 2^m)
    (i : ι) (b : Bool) (pos : 0 < weight (cut K i b f)) :
    ∃ k, Vanishes (cut K i b f) k ∧ weight (cut K i b f) = 2^k := by
  by_cases opp : 0 < weight (cut K i (!b) f)
  · have x := order h i b
    have := x.minimum pos
    have := (order h i (!b)).minimum opp
    have := split i b f
    have := pow_pred m
    exact ⟨_,x,by omega⟩
  have e : cut K i (!b) f = 0 := by
    funext x
    exact not_ne_iff.mp (fun hn => opp (weight_pos.mpr ⟨x,hn⟩))
  rw [fixed (LinearMap.mem_ker.mpr e)]
  exact ⟨m,h,min⟩

theorem minimum_fiber [DecidableEq K] (h : Vanishes f m) (min : weight f = 2^m)
    {Y y : Finset ι} (pos : 0 < (cell f Y y).card) :
    ∃ k : ℕ, (cell f Y y).card = 2^k := by
  induction Y using Finset.induction_on generalizing f m y with
  | empty =>
    obtain ⟨x,hx⟩ := card_pos.mp pos
    have e : y = ∅ := by simpa using (mem_cell.mp hx).2.symm
    exact ⟨m,by simpa [e,cell,weight] using min⟩
  | @insert i Y hi ih =>
    let b := decide (i ∈ y)
    have eq : cell f (insert i Y) y = cell (cut K i b f) Y (y.erase i) := by
      ext x
      rw [mem_cell,mem_cell,cut_apply]
      constructor
      · rintro ⟨u,rfl⟩
        simp [b,onSide,u,← inter_erase,erase_insert hi]
      rintro ⟨v,e⟩
      split at v
      · rename_i side
        have E : i ∈ x ↔ i ∈ y := by simpa [onSide,b] using side
        by_cases hx : i ∈ x
        · rw [inter_insert_of_mem hx,e,insert_erase (E.mp hx)]
          exact ⟨v,rfl⟩
        rw [inter_insert_of_notMem hx,e,erase_eq_of_notMem (mt E.mpr hx)]
        exact ⟨v,rfl⟩
      contradiction
    rw [eq] at pos ⊢
    obtain ⟨x,hx⟩ := card_pos.mp pos
    obtain ⟨k,hk,hmin⟩ := minimum_cut h min i b (weight_pos.mpr ⟨x,(mem_cell.mp hx).1⟩)
    exact ih hk hmin pos

theorem no_three [DecidableEq K] (h : Vanishes f m) (min : weight f = 2^m)
    (Y y : Finset ι) : (cell f Y y).card ≠ 3 := by
  intro e
  obtain ⟨k,hk⟩ := minimum_fiber h min (show 0 < (cell f Y y).card by omega)
  rcases k with _|k
  · simp [e] at hk
  rw [pow_succ] at hk
  omega

end Filtration

end Mettapedia.Combinatorics.WitnessRigidity
