import Mettapedia.Combinatorics.WitnessRigidity.CoincidentMap

/-!
# A formal projection from a coincident extension back to the original polynomial
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Coincident
open Finset MvPolynomial BooleanSlice
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {R : Type*} [CommRing R]

noncomputable section

variable {f g : Finset V → R} {n m : ℕ}

variable {p : MvPolynomial V R}

omit [DecidableEq V] [Fintype V] in
theorem wire_term (u : Finset (V ⊕ V)) :
    subst (wire R) (∏ i ∈ u, X i) = ∏ j ∈ u.toLeft, X j := by
  conv => lhs; rw [← toLeft_disjSum_toRight (u := u),prod_disjSum]
  simp [subst,wire]

theorem wire_multi [Nontrivial R] {q : MvPolynomial (V ⊕ V) R} (hq : Multi q) :
    Multi (subst (wire R) q) := by
  intro i
  rw [← hq.fix,canonical_sum,map_sum]
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro u _
  rw [map_mul,wire_term,subst,eval₂Hom_C]
  apply (degreeOf_mul_le _ _ _).trans
  rw [degreeOf_C,zero_add]
  apply (degreeOf_prod_le _ _ _).trans
  simp only [degreeOf_X,sum_ite_eq]
  split <;> decide

def table (p : MvPolynomial V R) (s : Finset V) := eval (point R s) p

def lift (p : MvPolynomial V R) := poly (extend (table p))

variable [CharP R 2]

theorem lift_eval (p : MvPolynomial V R) (u : Finset (V ⊕ V)) :
    eval (point R u) (lift p) = extend (table p) u := by
  rw [lift,poly_eval,fixed]

omit [CharP R 2] in
theorem lift_coeff (p : MvPolynomial V R) (d : V ⊕ V →₀ ℕ) :
    coeff d (lift p) = if ∀ i, d i ≤ 1 then extend (table p) d.support else 0 :=
  poly_exact _ _

theorem project [Nontrivial R] (p : MvPolynomial V R) :
    subst (wire R) (lift p) = canonical p := by
  apply unique (wire_multi (poly_multi _)) (canonical_multi _)
  intro s
  rw [wire_eval,poly_eval,fixed,section_eq,canonical_point]
  rfl

theorem formal_lower [Nontrivial R] (h : Cost (lift p) n) :
    Cost (canonical p) n := by
  rw [← project]
  exact replacement h _ wire_gate

theorem formal_multi [Nontrivial R] (hp : Multi p) (h : Cost (lift p) n) :
    Cost p n := hp.fix ▸ formal_lower h

end

end Mettapedia.Combinatorics.WitnessRigidity.Coincident
