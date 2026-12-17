import RegularColumns

/-!
# Dual evaluations of the multiaffine identity

Each site has two coordinates, one for the constant and one for the
linear term. Selecting the latter on all but a small set leaves the
signed marginal on the remaining columns.
-/

namespace SignedFaces.Cube

open Finset Incidence Five

abbrev Sites := Finset I
abbrev s (z : Z) (i : I) := Incidence.slope (z i)
def form (z : Z) (x v : I → ℚ) := ∏ i, (x i + s z i * v i)

variable {S : Row} {a : Z → ℚ} {c : ℚ} {z : Z} {i j : I}

variable (h : Nine S a c)
include h

theorem Nine.dual (x v : I → ℚ) :
    ∑ z ∈ S, a z * form z x v = (∏ i, v i) + c * ∏ i, x i := by
  let P (x : I → ℚ) (v : I → ℚ) :=
    ∑ z ∈ S, a z * form z x v = (∏ i, v i) + c * ∏ i, x i
  have aux (A : Sites) (x v : I → ℚ) (fr : ∀ i, i ∉ A → x i = 1) : P x v := by
    induction A using Finset.induction_on generalizing x v with
    | empty =>
      have : x = fun _ => 1 := funext fun i => fr i (notMem_empty _)
      simpa [P,this,form,s,face] using h.expr v
    | @insert i A hi ih =>
      let y := Function.update x i 1
      let w := Function.update v i 0
      have hy (j) (n : j ∉ A) : y j = 1 := by
        by_cases q : j = i
        · simp [y,q]
        simpa [y,q] using fr j (by simp [q,n])
      have L := ih y v hy
      have R := ih y w hy
      unfold P at L R ⊢
      have split (z : Z) : a z * form z x v =
          a z * form z y v + (x i - 1) * (a z * form z y w) := by
        have eval (t : ℚ) : form z y (Function.update v i t) =
            (1 + s z i * t) * ∏ j, (x (i.succAbove j) + s z (i.succAbove j) * v (i.succAbove j)) := by
          simp [form,Fin.prod_univ_succAbove _ i,y]
        have q := eval (v i)
        rw [Function.update_eq_self] at q
        rw [q,show form z y w = _ from eval 0,form,Fin.prod_univ_succAbove _ i]
        ring
      rw [sum_congr rfl (fun z _ => split z),sum_add_distrib,← mul_sum,L,R]
      have vx : (∏ j, w j) = 0 := prod_eq_zero (mem_univ i) (Function.update_self ..)
      have xy : (∏ j, x j) = x i * ∏ j, y j := by
        rw [Fin.prod_univ_succAbove x i,Fin.prod_univ_succAbove y i]
        simp [y]
      rw [vx,xy]
      ring
  exact aux univ x v (by simp)

theorem Nine.moment (A : Sites) :
    ∑ z ∈ S, a z * ∏ i ∈ A, s z i =
      (if A = univ then 1 else 0) + if A = ∅ then c else 0 := by
  let x (i : I) : ℚ := if i ∈ A then 0 else 1
  let v (i : I) : ℚ := if i ∈ A then 1 else 0
  have e (z : Z) : form z x v = ∏ i ∈ A, s z i := by
    have q : ∏ i ∈ A, s z i = ∏ i, if i ∈ A then s z i else 1 := by
      simpa only [filter_mem_eq_inter,univ_inter] using
        (prod_filter (s := univ) (fun i => i ∈ A) (s z))
    rw [form,q]
    apply prod_congr rfl
    intro i _
    by_cases q : i ∈ A <;> simp [x,v,q]
  have w := h.dual x v
  simp_rw [e] at w
  rw [w]
  have pv : ∏ i, v i = if A = univ then 1 else 0 := by
    split_ifs with b
    · simp [v,b]
    obtain ⟨i,t⟩ : ∃ i, i ∉ A := by simpa [eq_univ_iff_forall] using b
    exact prod_eq_zero (mem_univ i) (by simp [v,t])
  rw [pv]
  by_cases b : A = ∅
  · simp [x,b]
  obtain ⟨i,t⟩ := nonempty_iff_ne_empty.mpr b
  rw [prod_eq_zero (s := univ) (f := x) (mem_univ i) (by simp [x,t])]
  simp [b]

theorem Nine.total : ∑ z ∈ top S, score a z = 1 := by
  have e := h.moment univ
  simp [show (univ : Sites) ≠ ∅ by decide] at e
  rw [top,sum_filter]
  refine Eq.trans (sum_congr rfl (g := fun z => a z * ∏ i, s z i) ?_) e
  intro z _
  by_cases v : dense z
  · simp [v,score,s]
  obtain ⟨i,t⟩ : ∃ i, z i = 1 := by simpa [dense] using v
  simp [v,prod_eq_zero (f := s z) (mem_univ i) (by norm_num [s,Incidence.slope,t])]

end SignedFaces.Cube
