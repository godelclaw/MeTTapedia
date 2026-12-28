import Mettapedia.Combinatorics.WitnessRigidity.BooleanSliceMatching

/-!
# A quadratic arithmetic circuit for the full edge cover truth table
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

def negate (p : MvPolynomial V R) := 1 - p

omit [DecidableEq V] [Fintype V] in
theorem Cost.negate (h : Cost f n) : Cost (negate f) (n+4) := by
  have hh := (Make.one _).add (((Gate.const (V := V) (S := ∅) (-1 : R)).make).mul h)
  rw [map_neg,map_one,neg_one_mul,← sub_eq_add_neg] at hh
  exact hh.more (by omega)

def anyHit {W : Type*} (p : V → W) : MvPolynomial W R :=
  negate (∏ i : V, negate (X (p i)))

omit [DecidableEq V] in
theorem anyHit_cost {W : Type*} (p : V → W) :
    Cost (anyHit p : MvPolynomial W R) (Fintype.card V * 6 + 1 + 4) := by
  have hh := prod_budget (S := ∅) (n := 5) univ (fun i => negate (X (p i) : MvPolynomial W R))
    (fun i _ => Cost.negate (Gate.var _).make)
  rw [card_univ] at hh
  exact Cost.negate hh

omit [DecidableEq V] in
theorem anyHit_point {W : Type*} [DecidableEq W] (p : V → W) (s : Finset W) :
    eval (point R s) (anyHit p) = if ∃ i, p i ∈ s then 1 else 0 := by
  simp only [anyHit,negate,map_sub,map_one,map_prod,eval_X,point]
  split
  · rename_i h
    obtain ⟨i,hi⟩ := h
    rw [prod_eq_zero (mem_univ i) (by rw [ite_eq_left hi,sub_self]),sub_zero]
  rename_i h
  push Not at h
  simp [h]

def cover (V R : Type*) [Fintype V] [CommRing R] : MvPolynomial (V × V) R :=
  (∏ i : V, anyHit (fun j => (i,j))) * ∏ j : V, anyHit (fun i => (i,j))

def small (m : ℕ) := 2*(m*(m*6+1+4+1)+1)+1

omit [DecidableEq V] in
theorem cover_cost : Cost (cover V R) (small (Fintype.card V)) := by
  have h (p : V → V → V × V) :=
    prod_budget (S := ∅) univ (fun i => anyHit (p i) : V → MvPolynomial (V × V) R)
      (fun i _ => anyHit_cost (p i))
  have hh := (h Prod.mk).mul (h (fun j i => (i,j)))
  rw [card_univ] at hh
  rw [small,two_mul]
  exact hh

theorem cover_eval (s : Finset (V × V)) : eval (point R s) (cover V R) = test R s := by
  simp only [cover,map_mul,map_prod,anyHit_point,test]
  by_cases h : ∀ i, ∃ j, (i,j) ∈ s
  · rw [prod_eq_one (fun i _ => ite_eq_left (h i)),one_mul]
    by_cases g : ∀ j, ∃ i, (i,j) ∈ s
    · rw [ite_eq_left (show Hits s from ⟨h,g⟩),prod_eq_one (fun j _ => ite_eq_left (g j))]
    rw [ite_eq_right (fun he : Hits s => g he.2)]
    obtain ⟨j,hj⟩ := not_forall.mp g
    exact prod_eq_zero (mem_univ j) (ite_eq_right hj)
  rw [ite_eq_right (fun he : Hits s => h he.1)]
  obtain ⟨i,hi⟩ := not_forall.mp h
  rw [prod_eq_zero (mem_univ i) (ite_eq_right hi),zero_mul]

end

end Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
