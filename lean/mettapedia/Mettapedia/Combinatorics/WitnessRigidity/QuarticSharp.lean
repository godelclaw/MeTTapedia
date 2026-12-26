import Mettapedia.Combinatorics.WitnessRigidity.QuarticRatio
import Mettapedia.Combinatorics.WitnessRigidity.LaurentSharp
import Mettapedia.Combinatorics.WitnessRigidity.MonicMinor

/-!
# Sharpness and the four by four minor test

The three-label upper bound is attained by both rank-three
examples. It also implies that every singular four by four matrix
of coefficient-one monomials has a vanishing minor of order two.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Laurent
open Finset Matrix

variable {Γ R J : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [Fintype R] [Fintype J] {u : R → J → Γ} {b k : ℕ}

theorem ByRatio.frequency (h : ByRatio (matrix u) k) (freq : Frequency u b) :
    Fintype.card R ≤ k * b := by
  classical
  obtain ⟨tag,h⟩ := h
  by_contra! bad
  obtain ⟨i,hi⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card tag
    (n := b) (by rwa [Fintype.card_fin])
  let S := {r | tag r = i}
  have large : b < Fintype.card S := by rwa [Fintype.card_subtype]
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt large)
  obtain ⟨⟨a,d,ap,q,eq⟩,_⟩ := h i ⟨r,r.property⟩
  have ne : a ≠ d := by
    rintro rfl
    exact ap 1 (fun _ => (one_mul _).symm)
  exact freq.apart S large a d ne q fun x => eq x x.property

namespace Sharp

def RatioExact {R : Type*} (M : Matrix R (Fin 4) (Frac ℤ)) :=
  M.rank = 3 ∧ Distinct M id ∧ ByRatio M 3 ∧ ∀ k, ByRatio M k → 3 ≤ k

theorem exact_ratios {n : ℕ} {u : Fin n → Fin 4 → ℤ}
    (size : 5 ≤ n) (freq : Frequency u 2) (h : Exact (matrix u)) :
    RatioExact (matrix u) := by
  refine ⟨h.1,h.2.1,three_ratios h.1 ⟨id,h.2.1⟩,fun k p => ?_⟩
  have le := p.frequency freq
  rw [Fintype.card_fin] at le
  omega

theorem five_ratios : RatioExact (matrix (exps five)) := by
  apply exact_ratios (by decide) _ five_exact
  unfold Frequency
  decide +kernel

theorem six_ratios : RatioExact (matrix (exps six)) := by
  apply exact_ratios (by decide) _ six_exact
  unfold Frequency
  decide +kernel

end Sharp

omit [Fintype J] [IsOrderedAddMonoid Γ] in
theorem single_frequency (free : Monic.NoTie u) : Frequency u 1 := by
  classical
  intro i j ij r
  apply card_le_one.mpr
  intro x hx y hy
  by_contra ne
  exact free x y ne i j ij (sub_eq_sub_iff_add_eq_add.mp
    (((mem_filter.mp hx).2).trans (mem_filter.mp hy).2.symm) |>.trans (add_comm _ _))

theorem four_independent {u : Fin 4 → Fin 4 → Γ} (free : Monic.NoTie u) :
    (matrix u).rank = 4 := by
  have freq := single_frequency free
  have apart : Distinct (matrix u) id := by
    intro i j ne q eq
    exact freq.apart Set.univ (by simp) i j ne q fun r => eq r
  apply le_antisymm (by simpa using rank_le_card_width (matrix u))
  by_contra! low
  have bound := (three_selected apart low).frequency freq
  simp at bound

theorem four_det {u : Fin 4 → Fin 4 → Γ} (free : Monic.NoTie u) :
    (matrix u).det ≠ 0 := by
  have eq := four_independent free
  rw [rank_eq_finrank_span_cols] at eq
  have li : LinearIndependent (Frac Γ) (matrix u).col :=
    linearIndependent_iff_card_eq_finrank_span.mpr ((Fintype.card_fin _).trans eq.symm)
  exact isUnit_iff_ne_zero.mp ((matrix u).isUnit_iff_isUnit_det.mp
    (linearIndependent_cols_iff_isUnit.mp li))

end Mettapedia.Combinatorics.WitnessRigidity.Laurent
