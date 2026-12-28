import Mettapedia.Combinatorics.WitnessRigidity.BooleanSliceIdeal

/-!
# Shared prefix products and the pointwise certificate condition
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
open Finset MvPolynomial
open scoped Classical

variable {V : Type*} {R : Type*} [CommRing R]

noncomputable section

variable {S T U : Set (MvPolynomial V R)} {f g : MvPolynomial V R} {n m k : ℕ}

variable [DecidableEq V] {t u : Finset V}

open SignedMarginal

variable [Fintype V] {F : Visible V}

open Equiv

variable {P : MvPolynomial (V × V) R} {A : Visible (V × V)}

variable {a : ℕ → MvPolynomial V R}

def prior (a : ℕ → MvPolynomial V R) (n : ℕ) := ∏ i ∈ range n, negate (a i)

omit [DecidableEq V] [Fintype V] in
theorem prior_step (a : ℕ → MvPolynomial V R) (n : ℕ) :
    prior a (n+1) = prior a n * negate (a n) := prod_range_succ _ _

omit [DecidableEq V] [Fintype V] in
theorem telescope (a : ℕ → MvPolynomial V R) (n : ℕ) :
    ∑ i ∈ range n, prior a i * a i = 1 - prior a n := by
  induction n with
  | zero => simp [prior]
  | succ n ih =>
    rw [sum_range_succ,ih,prior_step,negate,mul_sub,mul_one,sub_sub_eq_add_sub]
    rw [sub_add_eq_add_sub]

def Pointwise (a b : ℕ → MvPolynomial V R) (n : ℕ) :=
  ∀ s, eval (point R s) (∑ i ∈ range n, b i * a i) = 1

omit [Fintype V] in
theorem pointwise (h : ∀ s, ∃ i < n, eval (point R s) (a i) = 1) :
    Pointwise a (prior a) n := by
  intro s
  obtain ⟨i,hi,he⟩ := h s
  rw [telescope,prior,map_sub,map_one,map_prod,prod_eq_zero (mem_range.mpr hi),sub_zero]
  rw [negate,map_sub,map_one,he,sub_self]

omit [DecidableEq V] [Fintype V] in
theorem prior_cost (h : Make ∅ (before a n) m) :
    Make ∅ (before (prior a) (n+1)) (m + (1+5*n)) := by
  have hh (k : ℕ) (hk : k ≤ n) :
      Make (before a n) (before (prior a) (k+1) ∪ before a n) (1+5*k) := by
    induction k with
    | zero =>
      rw [mul_zero,add_zero]
      apply ((Make.one _).lift (Set.Subset.refl _)).target
      apply Set.union_subset_union_left
      rintro p ⟨i,hi,rfl⟩
      rw [show i = 0 by omega]
      simp [prior]
    | succ k ih =>
      have h₀ := Make.wire (show prior a k ∈ before (prior a) (k+1) ∪ before a n from
        Or.inl ⟨k,by omega,rfl⟩)
      have h₁ := Make.wire (show a k ∈ before (prior a) (k+1) ∪ before a n from
        Or.inr ⟨k,by omega,rfl⟩)
      have he := h₀.mul h₁.negate
      rw [← prior_step] at he
      rw [Nat.mul_succ,← Nat.add_assoc]
      refine (ih (by omega)).comp ((he.lift (Set.Subset.refl _)).target ?_)
      rintro p (⟨j,hj,rfl⟩|hp)
      · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | h
        · exact Or.inl rfl
        exact Or.inr (Or.inl ⟨j,h,rfl⟩)
      exact Or.inr (Or.inr hp)
  exact h.comp ((hh n le_rfl).target Set.subset_union_left)

omit [Fintype V] in
theorem first {a : ℕ → MvPolynomial V Two} (h : Make ∅ (before a n) m)
    (hu : ¬ ∃ s, ∀ i < n, eval (point Two s) (a i) = 0) :
    ∃ b, Pointwise a b n ∧ Make ∅ (before b (n+1)) (m + (1+5*n)) := by
  refine ⟨prior a,pointwise ?_,prior_cost h⟩
  intro s
  by_contra! hn
  exact hu ⟨s,fun i hi => (two_values _).resolve_right (hn i hi)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
