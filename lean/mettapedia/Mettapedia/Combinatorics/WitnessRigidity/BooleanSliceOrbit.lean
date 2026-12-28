import Mettapedia.Combinatorics.WitnessRigidity.BooleanSlicePermutation

/-!
# One marked vertex and a shared sequence of matrix products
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

def walk (R : Type*) [CommRing R] (a : V) : ℕ → V → MvPolynomial (V × V) R
  | 0, j => if a = j then 1 else 0
  | n+1, j => ∑ i, walk R a n i * X (i,j)

theorem walk_eval (σ : Perm V) (a : V) (n : ℕ) (j : V) :
    eval (point R (edges σ)) (walk R a n j) =
      if (σ ^ n) a = j then 1 else 0 := by
  induction n generalizing j with
  | zero => by_cases h : a = j <;> simp [walk,h]
  | succ n ih =>
    rw [walk,map_sum,pow_succ',Perm.mul_apply]
    simp only [map_mul,ih,eval_X,point,mem_edges,ite_mul,one_mul,zero_mul,
      sum_ite_eq,mem_univ,ite_true]

def visits (R : Type*) [CommRing R] (a j : V) :=
  negate (∏ i ∈ range (Fintype.card V), negate (walk R a i j))

def spanning (R : Type*) [CommRing R] (a : V) := ∏ j : V, visits R a j

theorem visits_eval (σ : Perm V) (a j : V) :
    eval (point R (edges σ)) (visits R a j) =
      if ∃ i < Fintype.card V, (σ^i) a = j then 1 else 0 := by
  simp only [visits,negate,map_sub,map_one,map_prod,walk_eval]
  split
  · rename_i h
    obtain ⟨i,hi,he⟩ := h
    rw [prod_eq_zero (mem_range.mpr hi) (by rw [ite_eq_left he,sub_self]),sub_zero]
  rename_i h
  rw [prod_eq_one,sub_self]
  intro i hi
  rw [ite_eq_right (fun he => h ⟨i,mem_range.mp hi,he⟩),sub_zero]

omit [DecidableEq V] in
theorem visits_iff (σ : Perm V) (a : V) :
    σ.IsCycleOn Set.univ ↔ ∀ j : V, ∃ i < Fintype.card V, (σ^i) a = j := by
  constructor
  · intro h j
    have hh : σ.IsCycleOn (univ : Finset V) := by simpa using h
    simpa using hh.exists_pow_eq (mem_univ a) (mem_univ j)
  intro h
  have he (j : V) : σ.SameCycle a j := by
    obtain ⟨i,_,rfl⟩ := h j
    exact Perm.SameCycle.rfl.pow_right
  exact ⟨Set.bijOn_univ.mpr σ.bijective,fun i _ j _ => (he i).symm.trans (he j)⟩

theorem spanning_eval (σ : Perm V) (a : V) :
    eval (point R (edges σ)) (spanning R a) = if σ.IsCycleOn Set.univ then 1 else 0 := by
  rw [spanning,map_prod]
  split
  · rename_i h
    exact prod_eq_one (fun j _ => (visits_eval _ _ _).trans (ite_eq_left ((visits_iff σ a).mp h j)))
  rename_i h
  obtain ⟨j,hj⟩ := not_forall.mp (mt (visits_iff σ a).mpr h)
  exact prod_eq_zero (mem_univ j) ((visits_eval _ _ _).trans (ite_eq_right hj))

def recognize (R : Type*) [CommRing R] (a : V) := permutationTest V R * spanning R a

theorem recognizes (a : V) (s : Finset (V × V)) :
    eval (point R s) (recognize R a) = accept R s := by
  rw [recognize,map_mul,perm_point,accept]
  split
  · rename_i h
    obtain ⟨σ,rfl⟩ := h
    rw [one_mul,spanning_eval]
    have he : Cycle (edges σ) ↔ σ.IsCycleOn Set.univ := by
      constructor
      · rintro ⟨τ,hτ,ht⟩
        rwa [← edges_injective ht]
      exact fun h => ⟨σ,h,rfl⟩
    simp only [he]
  rename_i h
  exact (zero_mul _).trans (ite_eq_right
    (show ¬ Cycle s from fun ⟨σ,_,hs⟩ => h ⟨σ,hs⟩)).symm

end

end Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
