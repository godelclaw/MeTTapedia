import Mettapedia.Combinatorics.WitnessRigidity.CoincidentSide

/-!
# The functional cost of extending a table with no extra advice
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Coincident
open Finset MvPolynomial BooleanSlice
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {R : Type*} [CommRing R]

noncomputable section

variable {f g : Finset V → R} {n m : ℕ}

variable {p q : MvPolynomial V R}

def topTest (p : MvPolynomial V R) := copy Sum.inl p * ∏ i : V ⊕ V, X i

def evaluator (p : MvPolynomial V R) :=
  run Sum.inl Sum.inr p + run Sum.inr Sum.inl p + topTest p

omit [DecidableEq V] in
theorem top_cost (hp : Cost p n) :
    Cost (topTest p) (n+((Fintype.card V+Fintype.card V)*2+1)+1) := by
  have hh := prod_budget (S := ∅) (n := 1) (univ : Finset (V ⊕ V))
    (X : _ → MvPolynomial (V ⊕ V) R) (fun _ _ => (Gate.var _).make)
  rw [card_univ,Fintype.card_sum] at hh
  exact Make.mul (copy_cost hp Sum.inl) hh

def size (v n : ℕ) := 3*n+28*v+8

omit [DecidableEq V] in
theorem evaluator_cost (hp : Cost p n) :
    Cost (evaluator p) (size (Fintype.card V) n) :=
  Make.more (((Make.add (run_cost hp Sum.inl Sum.inr) (run_cost hp Sum.inr Sum.inl))).add
    (top_cost hp)) (by unfold size; omega)

theorem top_eval (p : MvPolynomial V R) (u : Finset (V ⊕ V)) :
    eval (point R u) (topTest p) = peak (table p) u := by
  rw [topTest,map_mul,copy_eval,map_prod,peak]
  split
  · rename_i h
    rw [h,prod_eq_one (fun i _ => by simp [point]),mul_one]
    simp [read]
  rename_i h
  have hn : ¬ univ ⊆ u := by simpa using h
  obtain ⟨i,hi,hu⟩ := not_subset.mp hn
  rw [prod_eq_zero hi (by simp [point,hu]),mul_zero]

theorem evaluator_eval (p : MvPolynomial V R) (u : Finset (V ⊕ V)) :
    eval (point R u) (evaluator p) = extend (table p) u := by
  rw [evaluator,map_add,map_add,run_eval,run_eval,left_read,right_read,top_eval]
  rfl

variable [CharP R 2]

theorem upper (h : Functional p n) :
    Functional (lift p) (size (Fintype.card V) n) := by
  obtain ⟨q,hq,h⟩ := h
  have he : table q = table p := funext h
  refine ⟨evaluator q,evaluator_cost hq,?_⟩
  intro u
  rw [evaluator_eval,lift_eval,he]

theorem lower (h : Functional (lift p) n) : Functional p n := by
  obtain ⟨q,hq,h⟩ := h
  refine ⟨subst (wire R) q,replacement hq _ wire_gate,?_⟩
  intro s
  rw [wire_eval,h,lift_eval,section_eq]
  rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.Coincident
