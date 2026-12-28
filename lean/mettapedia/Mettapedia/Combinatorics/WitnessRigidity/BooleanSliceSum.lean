import Mettapedia.Combinatorics.WitnessRigidity.BooleanSliceModel

/-!
# Composing arithmetic circuits and charging output families
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
open Finset MvPolynomial
open scoped Classical

variable {V : Type*} {R : Type*} [CommRing R]

noncomputable section

variable {S T U : Set (MvPolynomial V R)} {f g : MvPolynomial V R} {n m k : ℕ}

theorem Make.add (h : Make S {f} n) (h' : Make S {g} m) :
    Make S {f+g} (n+m+1) :=
  (h.both h').comp (Gate.add (Or.inl rfl) (Or.inr rfl)).make

theorem Make.mul (h : Make S {f} n) (h' : Make S {g} m) :
    Make S {f*g} (n+m+1) :=
  (h.both h').comp (Gate.mul (Or.inl rfl) (Or.inr rfl)).make

theorem Make.wire (hf : f ∈ S) : Make S {f} 0 := .sub (Set.singleton_subset_iff.mpr hf)

theorem Make.zero (S : Set (MvPolynomial V R)) : Make S {0} 1 := by
  simpa only [map_zero] using (Gate.const (S := S) (0 : R)).make

theorem Make.one (S : Set (MvPolynomial V R)) : Make S {1} 1 := by
  simpa only [map_one] using (Gate.const (S := S) (1 : R)).make

variable {I : Type*} (s : Finset I) (a : I → MvPolynomial V R) (c : I → ℕ)

theorem sum_cost (h : ∀ i ∈ s, Make S {a i} (c i)) :
    Make S {∑ i ∈ s, a i} ((∑ i ∈ s, (c i + 1)) + 1) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using Make.zero S
  | @insert i t hi ih =>
    rw [sum_insert hi,sum_insert hi]
    have h₁ := h i (mem_insert_self _ _)
    have h₂ := ih (fun j hj => h j (mem_insert_of_mem hj))
    exact (h₁.add h₂).more (by omega)

theorem prod_cost (h : ∀ i ∈ s, Make S {a i} (c i)) :
    Make S {∏ i ∈ s, a i} ((∑ i ∈ s, (c i + 1)) + 1) := by
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty,sum_empty] using Make.one S
  | @insert i t hi ih =>
    rw [prod_insert hi,sum_insert hi]
    have h₁ := h i (mem_insert_self _ _)
    have h₂ := ih (fun j hj => h j (mem_insert_of_mem hj))
    exact (h₁.mul h₂).more (by omega)

theorem family_cost (h : ∀ i ∈ s, Make S {a i} (c i)) :
    Make S (a '' (s : Set I)) (∑ i ∈ s, c i) := by
  induction s using Finset.induction_on with
  | empty => exact .sub (by simp)
  | @insert i t hi ih =>
    rw [sum_insert hi,coe_insert,Set.image_insert_eq,← Set.singleton_union]
    have h₁ := h i (mem_insert_self _ _)
    exact h₁.both (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem sum_budget (h : ∀ i ∈ s, Make S {a i} n) :
    Make S {∑ i ∈ s, a i} (s.card * (n+1) + 1) := by
  simpa only [sum_const,smul_eq_mul] using sum_cost s a (fun _ => n) h

theorem prod_budget (h : ∀ i ∈ s, Make S {a i} n) :
    Make S {∏ i ∈ s, a i} (s.card * (n+1) + 1) := by
  simpa only [sum_const,smul_eq_mul] using prod_cost s a (fun _ => n) h

end

end Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
