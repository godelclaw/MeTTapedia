import Mettapedia.Combinatorics.WitnessRigidity.CoincidentRouting

/-!
# A formal lower bound with identical easy coefficients and values
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Coincident
open Finset MvPolynomial BooleanSlice
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {R : Type*} [CommRing R]

noncomputable section

variable {f g : Finset V → R} {n m : ℕ}

variable {p q : MvPolynomial V R}

variable [CharP R 2] [Nontrivial R]

theorem cycle_project (a : V) :
    homogeneousComponent (Fintype.card V)
      (subst (wire R) (lift (recognize R a))) = hamiltonian V R := by
  rw [project,cycle_component]

theorem cycle_lower (a : V) (h : Cost (lift (recognize R a)) n) :
    Cost (hamiltonian V R) (n * fee (Fintype.card V)) := by
  rw [← cycle_component a]
  exact (formal_lower h).extract _

omit [Nontrivial R] in
theorem cycle_upper (a : V) :
    Functional (lift (recognize R a))
      (cycleCost (Fintype.card V) + 30*Fintype.card (V × V) + 12) :=
  additive ⟨_,cycle_cost a,fun _ => rfl⟩

omit [Nontrivial R] in
theorem cycle_read (a : V) (u : Finset ((V × V) ⊕ (V × V))) :
    (lift (recognize R a)).coeff (index u) = eval (point R u) (lift (recognize R a)) ∧
    eval (point R u) (lift (recognize R a)) =
      if permitted u.toLeft u.toRight then accept R (u.toLeft ∩ u.toRight) else 0 := by
  simpa only [recognizes] using one_query (recognize R a) u

/-- At squarefree exponents a single circuit suffices for both requests.
At any other exponent the coefficient is zero. -/
theorem separation (a : V) (h : ¬ Cost (hamiltonian V R) (n*fee (Fintype.card V))) :
    ∃ p : MvPolynomial ((V × V) ⊕ (V × V)) R, AgreesWithSelf p ∧ ¬ Cost p n ∧
      ∃ q, Cost q (cycleCost (Fintype.card V) + 30*Fintype.card (V × V) + 12) ∧
        (∀ u, eval (point R u) p = eval (point R u) q) ∧
        ∀ d : (V × V) ⊕ (V × V) →₀ ℕ, p.coeff d =
          if ∀ i, d i ≤ 1 then eval (point R d.support) q else 0 := by
  obtain ⟨q,hq,he⟩ := cycle_upper (R := R) a
  refine ⟨lift (recognize R a),coincident _,fun hc => h (cycle_lower a hc),q,hq,
    fun u => (he u).symm,?_⟩
  intro d
  rw [he,lift_eval,lift_coeff]

end

end Mettapedia.Combinatorics.WitnessRigidity.Coincident
