import Mettapedia.Combinatorics.WitnessRigidity.CoincidentLookup

/-!
# Additive cost with one copy of the input circuit
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Coincident
open Finset MvPolynomial BooleanSlice
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {R : Type*} [CommRing R]

noncomputable section

variable {f g : Finset V → R} {n m : ℕ}

variable {p q : MvPolynomial V R}

variable {W : Type*}

def meet (R : Type*) [CommRing R] (i : V) : MvPolynomial (V ⊕ V) R :=
  X (Sum.inl i) * X (Sum.inr i)

omit [DecidableEq V] in
theorem meet_cost (h : Cost p n) :
    Cost (subst (meet R) p) (Fintype.card V+Fintype.card V+n) := by
  let B := (X : V ⊕ V → MvPolynomial (V ⊕ V) R) '' (univ : Finset (V ⊕ V))
  have hh : Make ∅ B (Fintype.card V+Fintype.card V) := by
    have hh := family_cost (S := ∅) (univ : Finset (V ⊕ V))
      (X : _ → MvPolynomial (V ⊕ V) R) (fun _ => 1) (fun _ _ => (Gate.var _).make)
    rw [sum_const,smul_eq_mul,mul_one,card_univ,Fintype.card_sum] at hh
    exact hh
  have he (i : V) : Gate B (meet R i) :=
    .mul (Set.mem_image_of_mem _ (mem_univ _)) (Set.mem_image_of_mem _ (mem_univ _))
  have ht := route h (meet R) he
  rw [Set.image_empty,Set.empty_union,Set.image_singleton] at ht
  exact hh.comp (ht.target Set.subset_union_left)

omit [Fintype V] in
theorem meet_eval (p : MvPolynomial V R) (u : Finset (V ⊕ V)) :
    eval (point R u) (subst (meet R) p) = table p (u.toLeft ∩ u.toRight) := by
  rw [subst_eval,table]
  apply congrArg (fun x => eval x p)
  funext i
  simp only [point,meet,map_mul,eval_X,mem_inter,mem_toLeft,mem_toRight]
  split_ifs <;> simp_all

variable [CharP R 2]

theorem additive (h : Functional p n) :
    Functional (lift p) (n+30*Fintype.card V+12) := by
  obtain ⟨q,hq,h⟩ := h
  have he : table q = table p := funext h
  have ht : table (1 : MvPolynomial V R) = fun _ => 1 := funext fun _ => map_one _
  have hh := evaluator_cost (show Cost (1 : MvPolynomial V R) 1 from Make.one _)
  refine ⟨_,(Make.mul hh (meet_cost hq)).more (by unfold size; omega),?_⟩
  intro u
  rw [map_mul,evaluator_eval,ht,meet_eval,he,lift_eval,mask (table p)]

end

end Mettapedia.Combinatorics.WitnessRigidity.Coincident
