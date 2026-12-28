import Mettapedia.Combinatorics.WitnessRigidity.BooleanSliceOrbit

/-!
# A cubic gate budget for the Boolean cycle indicator in every characteristic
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

omit [DecidableEq V] [Fintype V] in
theorem Make.negate (h : Make S {f} n) : Make S {negate f} (n+4) := by
  have hh := (Make.one _).add (((Gate.const (V := V) (S := S) (-1 : R)).make).mul h)
  rw [map_neg,map_one,neg_one_mul,← sub_eq_add_neg] at hh
  exact hh.more (by omega)

def stages (R : Type*) [CommRing R] (a : V) (n : ℕ) :=
  {p | ∃ i ≤ n, ∃ j, walk R a i j = p}

def advance (m : ℕ) := m*(m*3+1)

theorem walk_cost (a : V) (n : ℕ) :
    Make ∅ (stages R a n) (Fintype.card V + n*advance (Fintype.card V)) := by
  induction n with
  | zero =>
    have hh := family_cost (S := ∅) univ (walk R a 0) (fun _ => 1)
      (by intro i _; rw [walk]; split; exact Make.one _; exact Make.zero _)
    rw [sum_const,card_univ,smul_eq_mul,mul_one] at hh
    rw [zero_mul,add_zero]
    apply hh.target
    rintro p ⟨i,hi,j,rfl⟩
    exact ⟨j,mem_univ _,by rw [Nat.eq_zero_of_le_zero hi]⟩
  | succ n ih =>
    let m := Fintype.card V
    have hh (j : V) : Make (stages R a n) {walk R a (n+1) j} (m*3+1) := by
      have he := sum_budget (S := stages R a n) (n := 2) univ
        (fun i => walk R a n i * X (i,j))
        (fun i _ => (Make.wire (show walk R a n i ∈ stages R a n from
          ⟨n,le_rfl,i,rfl⟩)).mul (Gate.var _).make)
      rw [card_univ] at he
      rw [walk]
      exact he
    have ha := family_cost univ (walk R a (n+1)) (fun _ => m*3+1) (fun i _ => hh i)
    rw [sum_const,card_univ,smul_eq_mul] at ha
    rw [Nat.succ_mul,← Nat.add_assoc]
    refine ih.comp ((ha.lift (Set.Subset.refl _)).target ?_)
    rintro p ⟨i,hi,j,rfl⟩
    rcases Nat.eq_or_lt_of_le hi with rfl | h
    · exact Or.inl ⟨j,mem_univ _,rfl⟩
    exact Or.inr ⟨i,by omega,j,rfl⟩

def orbitCost (m : ℕ) := m + m*advance m + (m*(m*5+1+4+1)+1)

theorem spanning_cost (a : V) : Cost (spanning R a) (orbitCost (Fintype.card V)) := by
  let m := Fintype.card V
  have hh (j : V) : Make (stages R a m) {visits R a j} (m*5+1+4) := by
    have he := prod_budget (S := stages R a m) (n := 4) (range m)
      (fun i => negate (walk R a i j)) (fun i hi =>
        (Make.wire (show walk R a i j ∈ stages R a m from
          ⟨i,(mem_range.mp hi).le,j,rfl⟩)).negate)
    rw [card_range] at he
    exact he.negate
  have ha := prod_budget univ (visits R a) (fun j _ => hh j)
  rw [card_univ] at ha
  exact (walk_cost a m).comp ha

def cycleCost (m : ℕ) := permSize m + orbitCost m + 1

theorem cycle_cost (a : V) : Cost (recognize R a) (cycleCost (Fintype.card V)) :=
  Make.mul cost_permutation (spanning_cost a)

theorem agreement (a : V) : Agrees (recognize R a) := fun s _ => recognizes _ s

end

end Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
