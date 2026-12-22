import Mettapedia.Combinatorics.WitnessRigidity.TrioRecover
import Mettapedia.Combinatorics.WitnessRigidity.TrioLine

/-!
# Exact prices of all seven-valued observations on the ternary plane
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Trio
open Finset MvPolynomial
open scoped Classical
open Jet Mass Tensor Minor

variable {Y : Type*} {f : Point 2 → Y}

theorem low_score {p : Test 2} (z : p ≠ 0) {x : Point 2} (e : eval x p = 0) :
    score p x ≤ 1/3 := by
  obtain ⟨d,v,r⟩ := least z x
  rw [score,← r]
  exact ((order_one e).pay_le v).trans (by norm_num [pay])

theorem line (size : #(univ.image f) = 7) (h : Flat f) : Exact f (27/4) := by
  obtain ⟨y,d,u⟩ := h
  have b : y ∈ univ.image f := hits.mp (by omega)
  obtain ⟨a,g,c,ag,ac,gc,t⟩ := card_eq_three.mp d
  simp [t,ag,ac,gc] at u
  let p := test a g
  let trial : Trial 2 := ⟨Unit,fun _ => p,fun _ => 1,fun _ => nonzero a g,
    fun _ => one_pos,inferInstance⟩
  let w (i : Y) : ℚ := 1/3 + if i = y then 2/3 else 0
  refine ⟨minimum size,trial,w,fun i => ?_,fun x => ?_,?_⟩
  · unfold w; split <;> norm_num
  · have l : trial.load x = score p x := by simp [Trial.load,trial]
    rw [l]
    by_cases v : f x = y
    · simpa [w,v] using (score_le p x).trans
        (show (1:ℚ) ≤ 1/3+2/3 by norm_num)
    have m : x ∉ ({a,g,c} : Finset (Point 2)) := by
      rw [← t,in_cell]
      exact v
    simpa [w,v,p] using low_score (nonzero a g) (supported ag u m)
  have wsum : ∑ i ∈ univ.image f, w i = 3 := by
    simp [w,sum_add_distrib,size,b]
    norm_num
  have o : trial.cost = rate (test a g).totalDegree := by simp [Trial.cost,trial,p]
  rw [wsum,o]
  exact le_trans (by norm_num [rate] : (3:ℚ) ≤ 27/4 * rate 2)
    (mul_le_mul_of_nonneg_left (rate_anti (degree _ _)) (by norm_num))

theorem classify (size : #(univ.image f) = 7) :
    (Flat f ∧ Exact f (27/4)) ∨ (¬Flat f ∧ Exact f 7) := by
  by_cases h : Flat f
  · exact Or.inl ⟨h,line size h⟩
  exact Or.inr ⟨h,triangle size h⟩

theorem full (size : #(univ.image f) = 7) : Supports f 7 ↔ ¬Flat f := by
  refine ⟨fun s t => ?_,fun t => (triangle size t).1⟩
  have u := duality s (line size t).2
  norm_num at u

end Mettapedia.Combinatorics.WitnessRigidity.Trio
