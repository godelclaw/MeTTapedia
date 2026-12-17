import Mettapedia.Combinatorics.WitnessRigidity.BoundaryBoolean

/-!
# Rank and weight of overlapping complements

A strict upper bound on one complement controls the intersections
of that complement with all the others.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


theorem volume (pos : 0 < weight f) (dim : finrank F (readings f) ≤ 1+n) :
    weight f ≤ 2^n := by
  obtain ⟨Y,p⟩ := exists_pivot (weight_pos.mp pos)
  obtain ⟨T,_,sz,q⟩ := minimum_coordinates p
  have a : weight f = (cell f ∅ ∅).card := by simp [cell,weight]
  have u := q.cell_bound (empty_subset T) ∅
  rw [card_empty,Nat.sub_zero] at u
  rw [dimension p] at dim
  rw [a]
  exact u.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

omit [DecidableEq ι] in
theorem overlap_weight (f : Finset ι → F) (cover : ∀ x, g x ≠ 0 ∨ h x ≠ 0) :
    weight (f*g) + weight (f*h) = weight f + weight (f*(g*h)) := by
  have w (v : Finset ι → F) : weight v = ∑ x, if v x ≠ 0 then 1 else 0 := by
    rw [← sum_filter]
    simp [weight]
  simp only [w,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases a : f x = 0
  · simp [a]
  rcases cover x with l|l <;> simp [a,l,add_comm]

theorem overlap_bound (nn : 0 < n) (ord : Vanishes (f*g) n)
    (lh : LinearForm h) (cover : ∀ x, g x ≠ 0 ∨ h x ≠ 0)
    (pos : 0 < weight (f*(g*h))) (dim : 1+n+4 ≤ finrank F (readings f))
    (cap : finrank F (readings (f*h)) ≤ 1+n+2)
    (near : finrank F (readings (f*g)) ≤ 1+n+1) :
    1+n < finrank F (readings (f*g)) ∧
    2*(weight (f*g)+weight (f*h)) ≤ 2*weight f + 2^n := by
  have o : Vanishes (f*(g*h)) (n-1) := by rw [← mul_assoc]; exact ord.mul_linear lh
  have d := dimension_min o pos
  have a := submodular f cover
  have v := volume (n := n-1) pos (by omega)
  have e : 2^n = 2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel nn]
  have := overlap_weight f cover
  omega

theorem near_cap (ord : Vanishes f n) (pos : 0 < weight f)
    (low : 4*weight f < 7*2^n) : finrank F (readings f) ≤ 1+n+2 := by
  obtain ⟨Y,p,rfl⟩ := pivot_exact ord pos (by omega)
  rw [dimension p]
  have := rank_bound p low
  omega

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
