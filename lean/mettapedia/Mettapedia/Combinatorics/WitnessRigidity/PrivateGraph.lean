import Mettapedia.Combinatorics.WitnessRigidity.PrivateLayer
import Mettapedia.Combinatorics.WitnessRigidity.PrivateDirections

/-!
# Consequences of the face count for graph selectors and valid filter lists
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
open Finset CrossRead RereadGap SkipLaw SkipProgram ProbeProjection
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {G : I → I → Prop} {g : ℕ}
variable {L V K : Type*} [Fintype L]
variable {e : Labels G L → V} {F : K → Finset V}

/-- The basis controls the graph reduction even with the whole code visible. -/
theorem graph_selector [Fintype K] {D : ℕ} (h : GapHard D G)
    (b : Labels G L) (he : Function.Injective e) (F : K → Finset V)
    (hc : Fintype.card K * (basis (directions G (Fintype.card I / gapDenominator D)) b).card <
      Fintype.card (Labels G L)) :
    ∃ d : Labels G L,
      (∀ x, fiber (restriction G L) e d x (e d)) ∧
      ∀ (J : Type) [Fintype J] (p : Wiring I J), p.Separate univ →
      ∀ (Q : Type) [Fintype Q] (M : Machine J Q) (out : Q → K),
      (∀ x, Selects M out (p.bit x)
        (Isolation.Success (fiber (restriction G L) e d x) F) (Fintype.card I / 10000)) →
      2^(Fintype.card I / D) ≤ Fintype.card Q := by
  obtain ⟨d,yes,hd⟩ := positive (F := F) he b hc
  exact ⟨d,center _ e d,fun _ _ _ hp _ _ _ _ hs => hard_select h hd hs hp⟩

omit [Fintype L] in
theorem preserve_failure {J X : Type*} {R : X → V → Prop} {U : J → Finset V}
    (h : ∀ d, ¬ Decodable G g e F d) (hu : Isolation.Valid R U) :
    Isolation.Valid R (Sum.elim F U) ∧ ∀ d, ¬ Decodable G g e (Sum.elim F U) d := by
  constructor
  · intro x hx
    obtain ⟨j,hj⟩ := hu x hx
    exact ⟨.inr j,hj⟩
  · rintro d ⟨yes,hd⟩
    exact h d ⟨yes ∘ Sum.inl,fun x k hk => hd x (.inl k) hk⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
