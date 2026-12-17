import Mettapedia.Combinatorics.WitnessRigidity.BoundaryCount

/-!
# The two-cut obstruction at rank four

If one lighter side has rank at most two, every second pivot
coordinate kills all its leading residual moments.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


theorem impossible_square {k l C D H e u : ℕ} (a : s ≤ 2)
    (tot : k+l+s+t = 8) (lC : k+C ≤ 4) (lD : l ≤ u)
    (lead : 0 < C-e) (same : C-e = D-H) (hd : H ≤ D)
    (meet : 4+C ≤ D+s)
    (bottom : min 3 D + H + 2*u + 2*s + 2*t ≤ 14+C+e)
    (narrow : 2*s < C+e+4 → k ≤ H) : False := by
  have w := narrow (by omega)
  omega

theorem square_charge (p : Pivot f (insert i (insert j Y))) (hi : i ∉ insert j Y) (hj : j ∉ Y)
    (w : Tight (cut F j c f) (insert i Y).card t)
    (x : Tight (cut F i b f) (insert j Y).card s)
    (eq : charge (insert i (insert j Y)).card (weight f) = tariff 4)
    (a : s ≤ 2) (z : t ≤ 3) :
    let C := box i j b c f
    let P := box i j b (!c) f
    let D := box i j (!b) (!c) f
    charge Y.card (weight P) + rank C Y + (high C Y:ℚ) = 2*s ∧
    charge Y.card (weight D) + 2*s + 2*t = 14 + rank C Y + high C Y := by
  dsimp only
  have e := charge_split f hi b
  rw [eq,x.eq,tariff_small (by omega)] at e
  have d : 4*tariff 4 = 14 := by norm_num [tariff,price]
  have v := charge_split (cut F i b f) hj c
  rw [x.eq,tariff_small (by omega)] at v
  have q := charge_split (cut F i (!b) f) hj c
  have ii : i ∉ Y := fun k => hi (mem_insert_of_mem k)
  have g := charge_split (cut F j c f) ii b
  rw [w.eq,tariff_small z,← cut_comm f j i c,← cut_comm f j i c] at g
  have h := (price_children (branch_pivot p hi b) hj c x (by omega)).1
  simp only [box_apply]
  constructor <;> linarith

theorem square (p : Pivot f (insert i (insert j Y))) (hi : i ∉ insert j Y) (hj : j ∉ Y)
    (w : Tight (cut F j c f) (insert i Y).card t)
    (x : Tight (cut F i b f) (insert j Y).card s)
    (eq : charge (insert i (insert j Y)).card (weight f) = tariff 4)
    (r4 : rank f (insert i (insert j Y)) = 4) (a : s ≤ 2) (z : t ≤ 3) :
    leading (box i j b c f) Y = 0 := by
  have ii : i ∉ Y := fun k => hi (mem_insert_of_mem k)
  have jj : j ∉ insert i Y := by simp only [mem_insert] at hi ⊢; grind
  have p' : Pivot f (insert j (insert i Y)) := by rwa [insert_comm]
  have m := (price_children (branch_pivot p hi b) hj c x (by omega)).2
  have same := leading_swap (branch_pivot p hi b) hj c
  have flip := leading_swap (branch_pivot p' jj (!c)) ii b
  have kl := lost_le (branch_pivot p' jj (!c)) ii (!b)
  rw [Bool.not_not,w.full_other p' jj,insert_comm,r4,← cut_comm f j i (!c),← cut_comm f j i (!c)] at kl
  rw [← cut_comm f j i (!c),← cut_comm f j i (!c)] at flip
  have share := same.trans flip
  let C := box i j b c f
  let D := box i j (!b) (!c) f
  have meet : 4 + rank C Y ≤ rank D Y + s := by unfold C D; rw [box_apply,box_apply]; omega
  have r : rank D Y ≤ 4 := by
    rw [rank,← rectangle p hi hj]
    exact (Submodule.finrank_map_le _ _).trans r4.le
  by_contra! no
  have lt : high D Y ≤ 3 := by
    change leading C Y = leading D Y at share
    change leading C Y ≠ 0 at no
    unfold leading at no share
    omega
  obtain ⟨k,l,tot,lo,hi',narrow⟩ := corner_count p hi hj w x r4
  obtain ⟨e,g⟩ := square_charge p hi hj w x eq a z
  have d := capped (branch_pivot (branch_pivot p hi (!b)) hj (!c)) lt
  refine impossible_square a tot lo hi' (Nat.pos_of_ne_zero no) share (high_le D Y) meet ?_ ?_
  · change ((min 3 (rank D Y) + high D Y + 2 * deeper D Y:ℕ):ℚ) ≤ charge Y.card (weight D) at d
    have v := add_le_add_left d (2*(s:ℚ)+2*t)
    unfold D at v
    rw [← add_assoc,← add_assoc,g] at v
    exact_mod_cast v
  intro small
  apply narrow
  have s' : 2*(s:ℚ) < rank (box i j b c f) Y + (high (box i j b c f) Y:ℚ) + 4 :=
    by exact_mod_cast small
  linarith

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
