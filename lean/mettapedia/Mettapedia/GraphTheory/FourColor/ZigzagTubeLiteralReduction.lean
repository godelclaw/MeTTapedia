import Mettapedia.GraphTheory.FourColor.SerialTwoRowDeletion

/-! # Literal two-row shortening in every cap context

This connects the uniform joint colouring law to deletion of actual original
vertices and their complete stars. The same argument applies at every width,
height and phase. The exterior may have arbitrary internal cap geometry;
class preservation consumes geometry of one sewn base, not a source colouring.
-/

namespace Mettapedia.GraphTheory.FourColor.ZigzagRing

open GoertzelV24OpenTangleComposition SerialTangleSmallCutTransfer
open GoertzelV24TwoEdgeCutMinimality SerialTwoRowDeletion TwoSidedBoundaryReindex

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq
  tubeVertexFintype tubeInteriorFintype appendRingVertexFintype appendRingInteriorFintype
set_option backward.isDefEq.respectTransparency false

variable (k : Nat) [NeZero k] {V I : Type}
  [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  (caps : OpenTangleData V I (Fin k ⊕ Fin k))

private theorem hidden_stars_congr (T U : HiddenTangle (Fin k) (Fin k))
    [Fintype T.V] [DecidableEq T.V] [Fintype T.I] [DecidableEq T.I]
    [Fintype U.V] [DecidableEq U.V] [Fintype U.I] [DecidableEq U.I]
    (h : T = U) (phase : Fin k)
    {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
    (next : RotationSystem W E) :
    Nonempty (RetainedStars (caps.composeRotationSystem
      (asOpen (reindex T.data (phasePorts k phase))) (Equiv.refl _)) next) ↔
    Nonempty (RetainedStars (caps.composeRotationSystem
      (asOpen (reindex U.data (phasePorts k phase))) (Equiv.refl _)) next) := by
  subst U
  congr!

/-- Exactly the two appended original rows are removed. -/
theorem phaseClosed_retainedStars (phase : Fin k) (n : Nat) :
    Nonempty (RetainedStars (phaseClosed k caps (Equiv.refl _) phase (n+2))
      (phaseClosed k caps (Equiv.refl _) (phase+1) n)) := by
  have literal : tube k (n+2) =
      HiddenTangle.appendRing k (HiddenTangle.appendRing k (tube k n)) := by
    rw [show n+2 = (n+1)+1 by omega, tube_succ, tube_succ]
  apply (hidden_stars_congr k caps _ _ literal phase
    (phaseClosed k caps (Equiv.refl _) (phase+1) n)).mpr
  convert (show Nonempty (RetainedStars
    (larger k caps (tube k n).data phase) (smaller k caps (tube k n).data phase)) from
    ⟨retainedStars k caps (tube k n).data phase⟩) using 1
  congr!

/-- Surviving original edges, the induction class and every smaller input
use the same two sewn maps and the same compatible boundary values. -/
theorem phaseClosed_literal_reduction (hk : 2 ≤ k)
    (base : BridgelessSphericalCubicMapData (phaseClosed k caps (Equiv.refl _) 0 0))
    (phase : Fin k) (n : Nat) :
    Nonempty (RetainedStars (phaseClosed k caps (Equiv.refl _) phase (n+2))
      (phaseClosed k caps (Equiv.refl _) (phase+1) n)) ∧
    BridgelessSphericalCubicMapData (phaseClosed k caps (Equiv.refl _) (phase+1) n) ∧
    Fintype.card (V ⊕ (tube k (n+2)).V) =
      Fintype.card (V ⊕ (tube k n).V) + 4*k ∧
    (∀ c : (phaseClosed k caps (Equiv.refl _) (phase+1) n).EdgeColoring Color,
      (phaseClosed k caps (Equiv.refl _) (phase+1) n).IsTaitEdgeColoring c →
      ∃ old : (phaseClosed k caps (Equiv.refl _) phase (n+2)).EdgeColoring Color,
        (phaseClosed k caps (Equiv.refl _) phase (n+2)).IsTaitEdgeColoring old ∧
        ∀ d, old ((phaseClosed k caps (Equiv.refl _) phase (n+2)).edgeOf
            (composeDartEquiv (.inl d))) =
          c ((phaseClosed k caps (Equiv.refl _) (phase+1) n).edgeOf
            (composeDartEquiv (.inl d)))) :=
  ⟨phaseClosed_retainedStars k caps phase n,
    phaseClosed_class k caps (Equiv.refl _) hk 0 (phase+1) 0 n base,
    by simpa using (phaseClosed_vertex_loss k (V := V) n 1),
    phaseClosed_reconstruct k caps (Equiv.refl _) phase n⟩

end
end Mettapedia.GraphTheory.FourColor.ZigzagRing
