import Mettapedia.Combinatorics.WitnessRigidity.WideMinorsRank
import Mettapedia.Combinatorics.WitnessRigidity.WideMinorsLaminar

/-!
# A formulation using ordinary rank and the row space over the fraction field

Any family covering the maximal column sets can be used to take the
gcd. A single reduced minor can be supplied independently.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WideMinors
open Finset Matrix MvPolynomial
open scoped Classical

variable {r : ℕ} {σ K R S I J : Type*}

open PrimitiveRows

open LaminarMinors

variable [Field K] [Fintype σ] [Fintype J] {U : σ → Set (Fin r × J)}
  {g p : Poly σ K}

theorem one_minor (lam : Laminar U) (rect : Rectangles U) (big : Large (board K U))
    (gp : Content (minors (board K U)) g)
    {j : Fin r → J} (eq : minors (board K U) j = g * p) :
    (count (board K U)).factorial * p.support.card ≤ r.factorial := by
  obtain ⟨q,hq,_⟩ := gp.reduced big
  obtain ⟨l,hl⟩ := big
  have ne := ne_zero_of_dvd_ne_zero hl (gp.1 l)
  have same := mul_left_cancel₀ ne (eq.symm.trans (hq j))
  rw [same]
  exact factorial lam rect ⟨l,hl⟩ gp hq j

theorem standard (F : Type*) [Field F] [Algebra (Poly σ K) F]
    [IsFractionRing (Poly σ K) F] (lam : Laminar U) (rect : Rectangles U)
    (rank : ((board K U).map (algebraMap (Poly σ K) F)).rank = r)
    {V : Submodule K (J → K)}
    (rows : ∀ v, v ∈ V ↔ (algebraMap (Poly σ K) F ∘ C ∘ v) ∈ Submodule.span F
      (Set.range (fun i => ((board K U).map (algebraMap (Poly σ K) F)) i)))
    {u : I → Fin r → J} (cover : Covers u)
    (gp : Content (minors (board K U) ∘ u) g)
    {j : Fin r → J} (eq : minors (board K U) j = g * p) :
    (Module.finrank K V).factorial * p.support.card ≤ r.factorial := by
  have big := (large_field F).mpr rank
  have e : V = constants (board K U) :=
    Submodule.ext fun v => (rows v).trans (constant_iff F big v).symm
  rw [e]
  exact one_minor lam rect big (cover.content.mp gp) eq

end Mettapedia.Combinatorics.WitnessRigidity.WideMinors
