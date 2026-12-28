import Mettapedia.Combinatorics.WitnessRigidity.BooleanSliceCanonical

/-!
# Formal circuit cost versus functional circuit cost over the Boolean cube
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

theorem canonical_component (f : MvPolynomial V R) (k : ℕ) :
    homogeneousComponent k (canonical f) = slice k (aggregate f) := by
  rw [canonical_sum,map_sum,slice,sum_filter]
  apply sum_congr rfl
  intro t _
  have hh : (∏ i ∈ t, X i : MvPolynomial V R).IsHomogeneous t.card := by
    simpa using IsHomogeneous.prod t (fun i => (X i : MvPolynomial V R))
      (fun _ => 1) (fun i _ => isHomogeneous_X R i)
  exact homogeneousComponent_of_mem (hh.C_mul _)

theorem minimum_component (hz : ∀ s : Finset V, s.card < k → eval (point R s) f = 0) :
    homogeneousComponent k (canonical f) = slice k (fun s => eval (point R s) f) := by
  rw [canonical_component]
  apply sum_congr rfl
  intro t ht
  have he := (mem_filter.mp ht).2
  rw [threshold f t (fun s hs => hz _ (by have := card_lt_card hs; omega))]

theorem cycle_component (a : V) :
    homogeneousComponent (Fintype.card V) (canonical (recognize R a)) = hamiltonian V R := by
  have hh (s : Finset (V × V)) (hs : s.card < Fintype.card V) :
      eval (point R s) (recognize R a) = 0 := by
    rw [recognizes,accept,ite_eq_right (fun h => hs.ne (cycle_card h))]
  rw [minimum_component hh,← slice_cycle]
  simp only [recognizes]

theorem cover_component :
    homogeneousComponent (Fintype.card V) (canonical (cover V R)) = permanent V R := by
  have hh (s : Finset (V × V)) (hs : s.card < Fintype.card V) :
      eval (point R s) (cover V R) = 0 := by
    rw [cover_eval,test,ite_eq_right (fun h => not_le_of_gt hs (hits_size h))]
  rw [minimum_component hh,← slice_permanent]
  simp only [cover_eval]

def Functional (f : MvPolynomial V R) (n : ℕ) :=
  ∃ g, Cost g n ∧ ∀ s, eval (point R s) g = eval (point R s) f

theorem cycle_gap [Nontrivial R] (a : V)
    (h : ¬ Cost (hamiltonian V R) (n * fee (Fintype.card V))) :
    ∃ f : MvPolynomial (V × V) R, Multi f ∧ ¬ Cost f n ∧
      Functional f (cycleCost (Fintype.card V)) ∧ ∀ s, eval (point R s) f = accept R s := by
  refine ⟨canonical (recognize R a),canonical_multi _,?_,
    ⟨_,cycle_cost a,fun s => (canonical_point _ s).symm⟩,
    fun s => (canonical_point _ s).trans (recognizes a s)⟩
  intro hc
  apply h
  rw [← cycle_component a]
  exact hc.extract _

theorem cover_gap [Nontrivial R]
    (h : ¬ Cost (permanent V R) (n * fee (Fintype.card V))) :
    ∃ f : MvPolynomial (V × V) R, Multi f ∧ ¬ Cost f n ∧
      Functional f (small (Fintype.card V)) ∧ ∀ s, eval (point R s) f = test R s := by
  refine ⟨canonical (cover V R),canonical_multi _,?_,
    ⟨_,cover_cost,fun s => (canonical_point _ s).symm⟩,
    fun s => (canonical_point _ s).trans (cover_eval s)⟩
  intro hc
  apply h
  rw [← cover_component]
  exact hc.extract _

end

end Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
