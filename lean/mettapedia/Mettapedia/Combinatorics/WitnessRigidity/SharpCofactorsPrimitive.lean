import Mettapedia.Combinatorics.WitnessRigidity.SharpCofactorsDeletion

/-!
# Attainment stated directly on a primitive cofactor vector
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SharpCofactors
open Finset Matrix MvPolynomial PrimitiveRows WideMinors MonomialChart LaminarMinors AssignmentTrace TightWeights DisjointCosets SharpPairs
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable [Field K] {A : ArrayM r (Poly σ K)} {i : Fin (r+1)}

/-- The deletion minors use no signs. The relations are computed
after signing, dividing by the common gcd and embedding constants. -/
def Hit (A : ArrayM r (Poly σ K)) (a : ℕ) (i : Fin (r+1)) :=
  ∃ (g : Poly σ K) (p : Row r (Poly σ K)),
    Content (minor A) g ∧ Primitive p ∧ (∀ j, minor A j = g * p j) ∧
    Primitive (signRow p) ∧ (∀ j, cof A j = g * signRow p j) ∧
    ∃ V : Submodule K (Row r K),
      (∀ v, v ∈ V ↔ (C ∘ v) ⬝ᵥ signRow p = 0) ∧ Module.finrank K V = a ∧
      a.factorial * (p i).support.card = r.factorial

theorem hit_iff (full : ∀ k, minor A k ≠ 0) :
    Hit A a i ↔ WideMinors.count A = a ∧ Attains A i.succAbove := by
  have big := LaminarMinors.nonzero ⟨i,full i⟩
  have gcd (g : Poly σ K) : Content (minor A) g ↔ Content (minors A) g :=
    cover.content
  constructor
  · rintro ⟨g,p,gp,_,eq,_,_,V,desc,rank,size⟩
    have same : relations A = V := by
      ext v
      exact (same_relations big eq v).trans (desc v).symm
    have dim : WideMinors.count A = a := by rw [count_eq,PrimitiveRows.dimension,same,rank]
    exact ⟨dim,g,p i,(gcd _).mp gp,eq i,by rwa [dim]⟩
  rintro ⟨dim,g,q,gp,hq,size⟩
  replace gp := (gcd g).mpr gp
  obtain ⟨p,eq,prim⟩ := gp.reduced ⟨i,full i⟩
  have ne := ne_zero_of_dvd_ne_zero (full i) (gp.1 i)
  have same := mul_left_cancel₀ ne ((eq i).symm.trans hq)
  exact ⟨g,p,gp,prim,eq,(signed_content gp).quotient big (signed_quotient eq),
    signed_quotient eq,relations A,same_relations big eq,by rwa [count_eq] at dim,
    by rwa [same,← dim]⟩

end Mettapedia.Combinatorics.WitnessRigidity.SharpCofactors
