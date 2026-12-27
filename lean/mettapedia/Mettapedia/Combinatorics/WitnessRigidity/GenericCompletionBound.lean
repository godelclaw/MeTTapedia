import Mettapedia.Combinatorics.WitnessRigidity.GenericCompletionSubstitution
import Mettapedia.Combinatorics.WitnessRigidity.GenericCompletionProfile
import Mettapedia.Combinatorics.WitnessRigidity.WideMinorsStandard

/-!
# The matroid upper bound after polynomial cancellation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GenericCompletion
open Finset Matrix MvPolynomial PrimitiveRows WideMinors
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

open MonomialChart

variable {τ : Type*} [Field K] {A : Table r J (Poly σ K)}
  {f : Poly σ K →+* Poly τ K}

theorem upper [Fintype J] (h : Chart f) (big : Large (A.map f)) (mon : Monomials (A.map f))
    (dirs : Directions A) {p g : Poly τ K} (gp : Content (minors (A.map f)) g)
    {j : Fin r → J} (hj : Function.Injective j) (eq : minors (A.map f) j = g * p) :
    p.support.card ≤ profile (constants (A.map f)) j := by
  have ha := (chart_large h).mp big
  obtain ⟨s,T,red,sat⟩ := ha.close
  obtain ⟨q,hq,_⟩ := gp.reduced big
  obtain ⟨d,term,hd⟩ := reduced h big red.full red.sub (sat.primitive ha red dirs) gp hq
  obtain ⟨l,hl⟩ := big
  have same := mul_left_cancel₀ (ne_zero_of_dvd_ne_zero hl (gp.1 l)) (eq.symm.trans (hq j))
  obtain ⟨w,_,fixed,span⟩ := sat.basis ha red
  have rows : ∀ i : s, (T.map f) i.val = C ∘ (pad w) i.val := by
    intro i
    funext k
    simp [pad_row,Matrix.map_apply,fixed,h.constants]
  have tiny : ∀ i ∉ s, ∀ k, ((T.map f) i k).support.card ≤ 1 := by
    intro i hi k
    obtain ⟨m,c,hc⟩ := mon i k
    rw [Matrix.map_apply] at hc
    rw [Matrix.map_apply,red.keep i hi,hc]
    exact (card_le_card support_monomial_subset).trans (by simp)
  have size := specialize _ rows tiny j
  rw [← map_minors,hd,term.size,
    intrinsic (span.trans (pad_span w).symm) (sat.count ha red) hj] at size
  rw [same,chart_constants h]
  exact size

open LaminarMinors

variable [Fintype σ] [Fintype J] {U : σ → Set (Fin r × J)} {g p : Poly σ K} {j : Fin r → J}

theorem bound (lam : Laminar U) (rect : Rectangles U) (big : Large (board K U))
    (gp : Content (minors (board K U)) g) (hj : Function.Injective j)
    (eq : minors (board K U) j = g * p) :
    p.support.card ≤ profile (constants (board K U)) j := by
  have mon := board_terms K U
  rw [← lam.transfer K] at big mon gp eq ⊢
  exact upper (lam.forest.chart K) big mon (rect.directions K) gp hj eq

theorem standard (F : Type*) [Field F] [Algebra (Poly σ K) F]
    [IsFractionRing (Poly σ K) F] (lam : Laminar U) (rect : Rectangles U)
    (rank : ((board K U).map (algebraMap (Poly σ K) F)).rank = r)
    {V : Submodule K (J → K)}
    (rows : ∀ v, v ∈ V ↔ (algebraMap (Poly σ K) F ∘ C ∘ v) ∈ Submodule.span F
      (Set.range (fun i => ((board K U).map (algebraMap (Poly σ K) F)) i)))
    {u : I → Fin r → J} (cover : Covers u)
    (gp : Content (minors (board K U) ∘ u) g)
    (hj : Function.Injective j) (eq : minors (board K U) j = g * p) :
    p.support.card ≤ profile V j := by
  have big := (large_field F).mpr rank
  have e : V = constants (board K U) :=
    Submodule.ext fun v => (rows v).trans (constant_iff F big v).symm
  rw [e]
  exact bound lam rect big (cover.content.mp gp) hj eq

end Mettapedia.Combinatorics.WitnessRigidity.GenericCompletion
