import Mettapedia.Combinatorics.WitnessRigidity.TrioCells

/-!
# Three support points of a ternary quadratic must be collinear
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Trio
open Finset MvPolynomial
open scoped Classical
open Jet Mass Tensor Minor

variable {Y : Type*} {f : Point 2 → Y}

theorem zeros {p : Test 2} (z : p ≠ 0) (e : p.totalDegree ≤ 2) :
    #{x | eval x p = 0} ≤ 6 := by
  rw [card_filter]
  have v (x : Point 2) : (if eval x p = 0 then 1 else 0) ≤ ord p x := by
    split_ifs with h
    · obtain ⟨d,r,u⟩ := least z x
      rw [← u]
      exact order_one h _ r
    exact Nat.zero_le _
  have g := sum_le_sum (s := univ) (fun x _ => v x)
  have t := total_order z
  exact g.trans (by omega)

theorem support_three {p : Test 2} (z : p ≠ 0) (e : p.totalDegree ≤ 2)
    {s : Finset (Point 2)} (g : #s = 3) (v : ∀ x ∉ s, eval x p = 0) :
    ∑ x ∈ s, x = 0 := by
  have r : sᶜ = univ.filter (fun x => eval x p = 0) := by
    apply eq_of_subset_of_card_le
    · intro x l
      exact mem_filter.mpr ⟨mem_univ _,v x (mem_compl.mp l)⟩
    rw [card_compl,g,show Fintype.card (Point 2) = 9 by simp [Point]]
    exact zeros z e
  have nonzero (x) (i : x ∈ s) : eval x p ≠ 0 := by
    intro u
    exact mem_compl.mp (r.symm ▸ (mem_filter.mpr ⟨mem_univ x,u⟩ :
      x ∈ univ.filter (fun w => eval w p = 0))) i
  have t : ∑ x ∈ s, eval x p = 0 := by
    rw [sum_subset (subset_univ s) (fun x _ => v x)]
    exact sum_eval_eq_zero p (by rw [Jet.size,Fintype.card_fin];omega)
  have q (i : Fin 2) : ∑ x ∈ s, eval x p * x i = 0 := by
    have d := totalDegree_mul p (X i)
    rw [totalDegree_X] at d
    have h := sum_eval_eq_zero (p * X i) (by rw [Jet.size,Fintype.card_fin];omega)
    rw [sum_subset (subset_univ s) (fun x _ a => by rw [v x a,zero_mul])]
    simpa using h
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp g
  simp [ab,ac,bc] at t
  have same : ∀ x y z : F, x ≠ 0 → y ≠ 0 → z ≠ 0 → x + (y + z) = 0 →
      y = x ∧ z = x := by decide
  have a' := nonzero a (by simp)
  obtain ⟨w,u⟩ := same _ _ _ a' (nonzero b (by simp)) (nonzero c (by simp)) t
  ext i
  have m := q i
  simp [ab,ac,bc,w,u,← mul_add] at m
  simpa [ab,ac,bc] using (m.resolve_left a')

end Mettapedia.Combinatorics.WitnessRigidity.Trio
