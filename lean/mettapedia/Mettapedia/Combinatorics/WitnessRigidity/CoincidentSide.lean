import Mettapedia.Combinatorics.WitnessRigidity.CoincidentRestriction

/-!
# Testing inclusion and reusing a Boolean input circuit
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Coincident
open Finset MvPolynomial BooleanSlice
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {R : Type*} [CommRing R]

noncomputable section

variable {f g : Finset V → R} {n m : ℕ}

variable {p q : MvPolynomial V R}

abbrev Side (V : Type*) := V → V ⊕ V

def read (l : Side V) (u : Finset (V ⊕ V)) := univ.filter (fun i => l i ∈ u)

def copy (l : Side V) (p : MvPolynomial V R) := subst (fun i => X (l i)) p

def implyGate (R : Type*) [CommRing R] (l r : Side V) (i : V) :
    MvPolynomial (V ⊕ V) R := negate (X (l i) * negate (X (r i)))

def run (l r : Side V) (p : MvPolynomial V R) :=
  copy l p * ∏ i : V, implyGate R l r i

omit [DecidableEq V] [Fintype V] in
theorem copy_cost (hp : Cost p n) (l : Side V) : Cost (copy l p) n :=
  replacement hp _ (fun i => .var (l i))

omit [DecidableEq V] in
theorem run_cost (hp : Cost p n) (l r : Side V) :
    Cost (run l r p) (n+(Fintype.card V*12+1)+1) := by
  have hh (i : V) : Cost (implyGate R l r i) 11 :=
    Cost.negate ((Gate.var _).make.mul (Cost.negate (Gate.var _).make))
  have he := prod_budget (S := ∅) univ (implyGate R l r) (fun i _ => hh i)
  rw [card_univ] at he
  exact Make.mul (copy_cost hp l) he

theorem copy_eval (p : MvPolynomial V R) (u : Finset (V ⊕ V)) (l : Side V) :
    eval (point R u) (copy l p) = table p (read l u) := by
  rw [copy,subst_eval,table]
  apply congrArg (fun x => eval x p)
  funext i
  simp [point,read]

theorem run_eval (p : MvPolynomial V R) (u : Finset (V ⊕ V)) (l r : Side V) :
    eval (point R u) (run l r p) = incidence (table p) (read l u) (read r u) := by
  rw [run,map_mul,copy_eval,map_prod,incidence]
  split
  · rename_i h
    rw [prod_eq_one,mul_one]
    intro i _
    by_cases hi : l i ∈ u
    · have he : r i ∈ u := (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ _,hi⟩))).2
      simp [implyGate,negate,point,he]
    simp [implyGate,negate,point,hi]
  rename_i h
  obtain ⟨i,hi,hn⟩ := not_subset.mp h
  have ht := (mem_filter.mp hi).2
  have he : r i ∉ u := fun h => hn (mem_filter.mpr ⟨mem_univ _,h⟩)
  rw [prod_eq_zero (mem_univ i) (by simp [implyGate,negate,point,ht,he]),mul_zero]

theorem left_read (u : Finset (V ⊕ V)) : read Sum.inl u = u.toLeft := by
  ext i
  simp [read]

theorem right_read (u : Finset (V ⊕ V)) : read Sum.inr u = u.toRight := by
  ext i
  simp [read]

end

end Mettapedia.Combinatorics.WitnessRigidity.Coincident
