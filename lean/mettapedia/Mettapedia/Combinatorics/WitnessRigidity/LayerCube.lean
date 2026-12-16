import Mathlib.Data.Finset.Sum
import Mettapedia.Combinatorics.WitnessRigidity.LayerProducts

/-!
# Boolean and binomial interpolation matrices

A Boolean coordinate of weight w records one selected element.
A binomial coordinate of capacity n records a count in [0,n].
The entry at count j in column r is C(j,r), computed in the field.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LayerClosure

variable {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {n w a b : ℕ}

def boolean (K ι : Type*) [Field K] [DecidableEq ι] (w : ℕ) : Table K (Finset ι) where
  wt x := w * x.card
  eval x t := monomial K t x

abbrev cube (K : Type*) [Field K] (w n : ℕ) := boolean K (Fin n) w

def interval (K : Type*) [Field K] (w n : ℕ) : Table K (Fin (n+1)) where
  wt x := w * x.val
  eval x t := x.val.choose t.val

theorem boolean_reindex (K : Type*) [Field K] (w : ℕ) (e : ι ≃ κ) :
    Equivalent (boolean K ι w) (boolean K κ w) := by
  apply Equivalent.reindex (Equiv.Finset.congr e)
  · intro x
    simp [boolean]
  intro x t
  simp [boolean,monomial]

theorem sum_boolean (K ι κ : Type*) [Field K] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (w : ℕ) :
    Equivalent (boolean K ι w ×ᵂ boolean K κ w) (boolean K (ι ⊕ κ) w) := by
  apply Equivalent.reindex Finset.sumEquiv.symm.toEquiv
  · intro x
    simp [boolean,Table.prod,Nat.mul_add]
  intro x t
  change monomial K (t.1.disjSum t.2) (x.1.disjSum x.2) =
    monomial K t.1 x.1 * monomial K t.2 x.2
  by_cases h : t.1 ⊆ x.1 <;> simp [monomial,disjSum_subset,h]

theorem split_cube (K : Type*) [Field K] (w a b : ℕ) :
    Equivalent (cube K w (a+b)) (cube K w a ×ᵂ cube K w b) :=
  ((sum_boolean K _ _ w).trans (boolean_reindex K w finSumFinEquiv)).symm

theorem split_eq (K : Type*) [Field K] (w : ℕ) (e : n = a+b) :
    Equivalent (cube K w n) (cube K w a ×ᵂ cube K w b) := by
  rw [e]
  exact split_cube K w a b

theorem zero_right {X : Type*} [Fintype X] (A : Table K X) (w : ℕ) :
    Equivalent (A ×ᵂ cube K w 0) A := by
  let e : (X × Finset (Fin 0)) ≃ X :=
    ⟨Prod.fst, fun x => (x,∅), fun x => Prod.ext rfl (Subsingleton.elim _ _),fun _ => rfl⟩
  apply Equivalent.reindex e
  · rintro ⟨x,s⟩
    rw [Subsingleton.elim s ∅]
    simp [Table.prod,cube,boolean,e]
  rintro ⟨x,s⟩ ⟨t,u⟩
  rw [Subsingleton.elim u ∅]
  simp [Table.prod,cube,boolean,e,monomial]

end LayerClosure

end Mettapedia.Combinatorics.WitnessRigidity
