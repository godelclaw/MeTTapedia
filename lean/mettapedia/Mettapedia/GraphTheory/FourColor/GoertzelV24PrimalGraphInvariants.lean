import Mettapedia.GraphTheory.FourColor.GoertzelV24FramedBoundaryCounts
import Mettapedia.GraphTheory.FourColor.GoertzelV24RotationSystemPrimalFaceTransport
import Mettapedia.GraphTheory.FourColor.GoertzelV24RotationSystemPrimalEdgePresentation

/-! # Degree, cyclic order and Euler characteristic of an endpoint-simple rotation system -/

namespace Mettapedia.GraphTheory.FourColor

namespace GoertzelV24RotationSystemPrimalGraphBacking

open GoertzelV24FaceDualConnectedness

variable {V E : Type*} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E]

noncomputable section

local instance boundaryRotationPrimalGraphAdjDecidable
    (RS : RotationSystem V E) :
    DecidableRel (rotationPrimalGraph RS).Adj :=
  Classical.decRel _

/-- Restrict the canonical literal-dart equivalence to the darts based at one
vertex. -/
def primalDartsAtEquiv (RS : RotationSystem V E)
    (hinjective : Function.Injective RS.endpoints) (vertex : V) :
    { dart : RS.D // RS.vertOf dart = vertex } ≃
      { dart : (rotationPrimalGraph RS).Dart // dart.fst = vertex } :=
  (primalDartEquiv RS hinjective).subtypeEquiv (fun dart => by
    simp only [primalDartEquiv_fst])

/-- The computed primal graph has exactly the same local degree as its
endpoint-simple rotation-system presentation. -/
theorem incidentEdgeFinset_card_rotationPrimalGraph_eq_dartsAt_card
    (RS : RotationSystem V E)
    (hinjective : Function.Injective RS.endpoints) (vertex : V) :
    (incidentEdgeFinset (rotationPrimalGraph RS) vertex).card =
      (RS.dartsAt vertex).card := by
  rw [GoertzelV24FramedBoundaryCounts.incidentEdgeFinset_card_eq_degree
    (G := rotationPrimalGraph RS)]
  rw [← (rotationPrimalGraph RS).dart_fst_fiber_card_eq_degree vertex]
  unfold RotationSystem.dartsAt
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact (Fintype.card_congr (primalDartsAtEquiv RS hinjective vertex)).symm

end

end GoertzelV24RotationSystemPrimalGraphBacking

namespace GoertzelV24ClosedWebSpliceGraphAnnularCellulation

open GoertzelV24FaceDualConnectedness
open GoertzelV24FaceOrbitIncidence
open GoertzelV24RotationSystemPrimalEdgePresentation
open GoertzelV24RotationSystemPrimalFaceTransport
open GoertzelV24RotationSystemPrimalGraphBacking

variable {V E : Type*} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E]

noncomputable section

local instance invariantPrimalAdj (RS : RotationSystem V E) :
    DecidableRel (rotationPrimalGraph RS).Adj :=
  Classical.decRel _

local instance invariantEdgeEq
    (RS : RotationSystem V E) :
    DecidableEq (rotationPrimalGraph RS).edgeSet :=
  Subtype.instDecidableEq

/-- The canonical graph backing transports cyclic vertex rotations, not just
the bare vertex-preserving permutation. -/
theorem graphData_hasCyclicVertexRotations
    (RS : RotationSystem V E)
    (hinjective : Function.Injective RS.endpoints)
    (hcyclic : VertexRotationCyclic RS) :
    ∀ vertex,
      (graphData RS hinjective).vertexRotation.IsCycleOn
        {dart : (rotationPrimalGraph RS).Dart | dart.fst = vertex} := by
  intro vertex
  constructor
  · exact (graphData RS hinjective).vertexRotation.bijOn fun dart => by
      change ((graphData RS hinjective).vertexRotation dart).fst = vertex ↔
        dart.fst = vertex
      rw [(graphData RS hinjective).vertexRotation_fst]
  · intro left hleft right hright
    have hliteral := hcyclic
      ((primalDartEquiv RS hinjective).symm left)
      ((primalDartEquiv RS hinjective).symm right) (by
        rw [primalDartEquiv_symm_fst, primalDartEquiv_symm_fst]
        exact hleft.trans hright.symm)
    rcases hliteral with ⟨power, hpower⟩
    refine ⟨power, ?_⟩
    change (((primalDartEquiv RS hinjective).permCongr RS.rho) ^ power)
      left = right
    have hmap := MonoidHom.map_zpow
      (primalDartEquiv RS hinjective).permCongrHom.toMonoidHom RS.rho power
    calc
      _ = (primalDartEquiv RS hinjective).permCongr (RS.rho ^ power) left :=
        congrArg (fun permutation => permutation left) hmap.symm
      _ = primalDartEquiv RS hinjective
          ((RS.rho ^ power) ((primalDartEquiv RS hinjective).symm left)) := rfl
      _ = primalDartEquiv RS hinjective
          ((primalDartEquiv RS hinjective).symm right) :=
        congrArg (primalDartEquiv RS hinjective) hpower
      _ = right := (primalDartEquiv RS hinjective).apply_symm_apply right

/-- Endpoint-simple graph backing preserves the Euler characteristic of the
literal rotation system. -/
theorem graphData_euler_of_literal
    (RS : RotationSystem V E)
    (hinjective : Function.Injective RS.endpoints)
    (heuler :
      (Fintype.card V : Int) - Fintype.card E +
        Fintype.card (OrbitFace RS) = 2) :
    (Fintype.card V : Int) -
        Fintype.card (rotationPrimalGraph RS).edgeSet +
        Fintype.card (OrbitFace (graphData RS hinjective).toRotationSystem) =
      2 := by
  have hedges : Fintype.card E =
      Fintype.card (rotationPrimalGraph RS).edgeSet :=
    Fintype.card_congr (edgeEquiv RS hinjective)
  have hfaces : Fintype.card (OrbitFace RS) =
      Fintype.card (OrbitFace (graphData RS hinjective).toRotationSystem) :=
    Fintype.card_congr (graphFaceEquiv RS hinjective)
  omega

end

end GoertzelV24ClosedWebSpliceGraphAnnularCellulation

end Mettapedia.GraphTheory.FourColor
