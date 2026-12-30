import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderRank
import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderTrack

/-!
# A nonpositive cycle costs at least one full unit of packing capacity
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open Filter Topology SpokeFit PatternRate

variable {X Y K : Type*} {R : X → X → Prop} {c : X → X → ℝ} {a b n m : ℕ}


variable (C : Cycle R) {j : ↥C.nodes → Y}

variable [Fintype Y]

theorem Cycle.rank_size (hj : Function.Injective j) {T : Y → Y → Prop}
    (ht : ∀ i, T i i) (he : ∀ i, T (j i) (j (C.step i)))
    {p : Y → Y → ℝ} (hp : Normal p) (hn : ∑ i, p (j i) (j (C.step i)) ≤ 0) (n : ℕ) :
    alpha T p n ≤ (n+1)^Fintype.card Y * (Fintype.card Y - 1)^n := by
  let A : Matrix Y Y ℚ :=
    Matrix.of fun x y => if x = y then 1 else if C.track j x y then -1 else 0
  let w (i : Y) : ℚ := if i ∈ Set.range j then 1 else 0
  have fit : Fits (C.track j) A := by
    intro x y
    by_cases h : x = y
    · simp [A,h,Cycle.track]
    simp [A,h]
  obtain ⟨z,hz⟩ := C.alive
  have hw (i) : w (j i) = 1 := ite_eq_left ⟨i,rfl⟩
  apply AnchorOrder.rank_size (hw ⟨z,hz⟩) _ fit (fun i => Or.inl rfl) (C.transfer hj ht he hp hn)
  intro x
  by_cases hx : x ∈ Set.range j
  · obtain ⟨a,rfl⟩ := hx
    have hg : j (C.step a) ≠ j a := fun e => C.moves _ (hj e)
    have row (y : Y) : A (j a) y =
        (if j a = y then 1 else 0) - (if j (C.step a) = y then 1 else 0) := by
      have heq : C.track j (j a) y ↔ j a = y ∨ j (C.step a) = y := by
        simp [Cycle.track,hj.eq_iff]
      by_cases h : j a = y
      · subst y
        simp [A,hg]
      by_cases hy : j (C.step a) = y <;> simp [A,h,heq,hy]
    simp only [row,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,
      sum_ite_eq,mem_univ,ite_true,hw,sub_self]
  have row (y : Y) : A x y = if x = y then 1 else 0 := by
    have hl : ∀ i, j i ≠ x := fun i h => hx ⟨i,h⟩
    by_cases h : x = y <;> simp [A,Cycle.track,h,hl]
  simp only [row,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  exact ite_eq_right hx

theorem poly_upper {p : Y → Y → ℝ} {T : Y → Y → Prop} (hp : Normal p)
    (b k : ℕ) (h : ∀ n : ℕ, alpha T p n ≤ (n+1)^k * b^n) (m : ℕ) :
    alpha T p m ≤ b^m := by
  suffices hh : (alpha T p m : ℝ) ≤ (b : ℝ)^m by exact_mod_cast hh
  apply remove_poly (by positivity) m k
  intro n hn
  have he : alpha T p m ^ n ≤ alpha T p (m*n) := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hz : n = 0
      · simp [hz]
      rw [Nat.mul_succ,pow_succ]
      exact (Nat.mul_le_mul_right _ (ih (Nat.pos_of_ne_zero hz))).trans (supermul T hp _ _)
  rw [← pow_mul]
  exact_mod_cast he.trans (h (m*n))

theorem Cycle.defect (hj : Function.Injective j) {T : Y → Y → Prop}
    (ht : ∀ i, T i i) (he : ∀ i, T (j i) (j (C.step i)))
    {p : Y → Y → ℝ} (hp : Normal p) (hn : ∑ i, p (j i) (j (C.step i)) ≤ 0) (n : ℕ) :
    alpha T p n ≤ (Fintype.card Y - 1)^n :=
  poly_upper hp _ _ (C.rank_size hj ht he hp hn) _
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
