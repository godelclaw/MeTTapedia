import Mettapedia.Combinatorics.WitnessRigidity.SchurLetterEvaluation

/-!
# After one or two contractions the remaining codes obey the cubic bounds
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

omit [Fintype I] in
theorem mul_one_mem (ha : 1 ∈ A) (hb : 1 ∈ B) : 1 ∈ A*B :=
  one_mul (1 : I → ℚ) ▸ mul_mem_mul ha hb

theorem Orth.another (h : Orth w univ A B) (a : Full A) (b : 1 ∈ B)
    (ne : w o ≠ 0) : ∃ i, i ≠ o := by
  by_contra! no
  obtain ⟨x,hx,nz⟩ := a o
  have eq := h x hx 1 b
  rw [mul_one,tally_sum,sum_eq_single_of_mem o (mem_univ _) (fun i _ n => (n (no i)).elim)] at eq
  exact mul_ne_zero ne nz eq

theorem contract_four (a : Letter A o) (b : Letter B o) (c : Letter C o) (d : Letter D o)
    (ne : w o ≠ 0) (ha : Full H) (h : Orth w univ H (A*(B*(C*D)))) (st : s ⊆ Ordinary o)
    (kill : Detect H s o) : 9 + s.card ≤ (Ordinary o).card := by
  obtain ⟨i,hi⟩ := h.another ha (mul_one_mem a.one (mul_one_mem b.one (mul_one_mem c.one d.one))) ne
  obtain ⟨_,u⟩ := a.chart
  obtain ⟨_,v⟩ := b.chart
  obtain ⟨_,q⟩ := c.chart
  obtain ⟨_,r⟩ := d.chart
  have t := u.cons hi (v.cons hi (q.cons hi (r.cons hi (realizes_empty o))))
  rw [mul_one D] at t
  have cost := t.costs ne h (sdiff_subset (t := s)) (kill.shrink (by
    intro j hj
    obtain ⟨m,n⟩ := mem_sdiff.mp hj
    exact by_contra fun z => n (mem_sdiff.mpr ⟨m,z⟩)))
  have ge := CubicTest.four _ cost
  rw [card_sdiff_of_subset st] at ge
  omega

theorem contract_three (a : Letter A o) (b : Letter B o) (c : Letter C o)
    (ne : w o ≠ 0) (h : Orth w univ H (A*(B*C))) (st : s ⊆ Ordinary o)
    (kill : Detect H (Ordinary o \ s) o) (five : s.card = 5) : dim A (insert o s) ≤ 2 := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
  have io := ordinary_iff.mp (st hi)
  obtain ⟨_,u⟩ := a.chart
  obtain ⟨_,v⟩ := b.chart
  obtain ⟨_,q⟩ := c.chart
  have t := u.cons io (v.cons io (q.cons io (realizes_empty o)))
  rw [mul_one C] at t
  have flat := CubicTest.plane (t.costs ne h st kill) five
  apply u.flat st
  intro j hj k hk
  have e := flat j hj k hk
  simp only [Chart.probe,ordinaryAt_eq (ordinary_iff.mp (st hj)),
    ordinaryAt_eq (ordinary_iff.mp (st hk))] at e
  exact e

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
