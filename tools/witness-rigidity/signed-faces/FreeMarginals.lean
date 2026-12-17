import DualFaces

/-!
# Marginals on free sets of columns

A set of columns is free here if every lower word misses a site
outside it. Then the signed full scores on every fibre sum to the
uniform mass. This also applies when some of the coefficients in the
original expression are negative.
-/

namespace SignedFaces.Cube

open Finset Incidence Five

def Free (S : Row) (A : Sites) := ∀ z ∈ lower S, ∃ i, i ∉ A ∧ z i = 1
def cell (S : Row) (A : Sites) (x : Z) :=
  (top S).filter fun z => ∀ i ∈ A, z i = x i
def ask (i j : I) (z : Z) := (readAt z i,readAt z j)

variable {S : Row} {a : Z → ℚ} {c : ℚ} {A : Sites} {i j : I} {x z : Z}

theorem vanished (n : ¬dense z) : ∃ i, z i = 1 := by simpa [dense] using n

theorem Free.proper (f : Free S A) (m : (lower S).Nonempty) : A ≠ univ := by
  obtain ⟨z,hz⟩ := m
  obtain ⟨i,d,_⟩ := f z hz
  exact fun q => d (q.symm ▸ mem_univ i)

theorem part (S : Row) : (top S).card + (lower S).card = S.card :=
  card_filter_add_card_filter_not dense

theorem same_read {u v : Letter} (d : u ≠ 1) (e : v ≠ 1) :
    decide (u = 2) = decide (v = 2) ↔ u = v := by
  fin_cases u <;> fin_cases v <;> first | contradiction | decide

theorem ask_cell (i j : I) (f : dense x) (g : dense z) :
    ask i j z = ask i j x ↔ ∀ k ∈ ({i,j} : Sites), z k = x k := by
  simp [ask,readAt,same_read (g i) (f i),same_read (g j) (f j)]

theorem eval_dense (A : Sites) (f : dense x) (g : dense z) :
    form z (fun i => if i ∈ A then s x i else 0) (fun _ => 1) =
      if ∀ i ∈ A, z i = x i then parityOf z * 2^A.card else 0 := by
  split_ifs with b
  · have eq (i : I) :
        (if i ∈ A then s x i else 0) + s z i * 1 = s z i * (if i ∈ A then 2 else 1) := by
      by_cases t : i ∈ A
      · rw [ite_eq_left t,ite_eq_left t,mul_one,show s z i = s x i by rw [s,b i t]]
        ring
      simp [t]
    unfold form
    simp_rw [eq]
    rw [prod_mul_distrib]
    have p : ∏ i : I, (if i ∈ A then (2 : ℚ) else 1) = 2^A.card := by
      simpa only [filter_mem_eq_inter,univ_inter,prod_const] using
        (prod_filter (s := univ) (fun i => i ∈ A) (fun _ => (2 : ℚ))).symm
    rw [p]
    rfl
  push Not at b
  obtain ⟨i,t,n⟩ := b
  apply prod_eq_zero (mem_univ i)
  simp [t,s,two_signs _ (f i) _ (g i) n]

variable (h : Nine S a c)
include h

theorem Nine.marginal (free : Free S A) (p : A ≠ univ) (f : dense x) :
    (∑ z ∈ cell S A x, score a z) * 2^A.card = 1 := by
  let y (i : I) := if i ∈ A then s x i else 0
  have E := h.dual y (fun _ => 1)
  obtain ⟨i,n⟩ : ∃ i, i ∉ A := by simpa [eq_univ_iff_forall] using p
  have v : (∏ i, y i) = 0 := prod_eq_zero (mem_univ i) (by simp [y,n])
  rw [v,mul_zero,add_zero,prod_const_one] at E
  rw [cell,top,filter_filter,sum_mul,sum_filter]
  refine Eq.trans (sum_congr rfl ?_) E
  intro z hz
  by_cases g : dense z
  · unfold y
    rw [eval_dense A f g]
    by_cases q : ∀ i ∈ A, z i = x i
    · rw [ite_eq_left (And.intro g q),ite_eq_left q,score,mul_assoc]; rfl
    rw [ite_eq_right (fun v => q v.2),ite_eq_right q,mul_zero]
  obtain ⟨j,d,e⟩ := free z (mem_filter.mpr ⟨hz,g⟩)
  have w : form z y (fun _ => 1) = 0 :=
    prod_eq_zero (mem_univ j) (by simp [y,d,s,e,Incidence.slope])
  simp [g,w]

theorem Nine.ask_all (diff : i ≠ j) (free : Free S {i,j}) :
    (top S).image (ask i j) = univ := by
  have ne : ({i,j} : Sites) ≠ univ := fun v => by
    obtain ⟨t,t₁,t₂⟩ := third i j (by decide)
    have m : t ∈ ({i,j} : Sites) := v.symm ▸ mem_univ t
    simp [t₁,t₂] at m
  have ij : i ≠ j → ∀ u v, ∃ x ∈ top S, ask i j x = (u,v) := by
    intro n u v
    let r : Point 4 := fun k => if k = i then u else v
    have q := h.marginal free ne (corner_dense r)
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr (show cell S {i,j} (corner r) ≠ ∅ by
      intro t; simp [t] at q)
    obtain ⟨m,e⟩ := mem_filter.mp hx
    refine ⟨x,m,?_⟩
    rw [(ask_cell i j (corner_dense r) (mem_filter.mp m).2).mpr e]
    simp [ask,read_corner,r,n.symm]
  apply eq_univ_of_forall
  rintro ⟨u,v⟩
  exact mem_image.mpr (ij diff u v)

end SignedFaces.Cube
