import MettapediaFourColor.TriangleChainSound
import MettapediaFourColor.Orbit9Assembly
import FourColor.Present5
import FourColor.Present6
import MettapediaFourColor.Sector7Coverage
import FourColor.Present8

/-!
# Complete assembly with compatible boundary-triangle repair chains

The 633 coverage entries and 32 rules remain. One uniform repair theorem,
with exact native geometry and compatible contracts, replaces 56 further
independent certificates relative to the 529-certificate assembly. This
endpoint retains 473 original certificates, including R360.

The classical mathematics is due to Robertson, Sanders, Seymour and
Thomas, Gonthier and Werner, and Chris Emery. Compact universal coverage
by a few structural families remains a separate obligation.
-/

namespace FourColor.TriangleChainComplete

theorem no_minimalCounterExample {D : Type} [Finite D] (G : Hypermap D) :
    ¬ G.MinimalCounterExample :=
  Hypermap.not_minimalCounterExample TriangleChainSound.redpart_sound
    exclude5 exclude6 Sector7Coverage.exclude7 exclude8
    Orbit9.exclude9 Orbit10.exclude10 Orbit11.exclude11

theorem fourColorTheorem : FourColorTheorem :=
  fourColorTheorem_of_unavoidability no_minimalCounterExample

theorem colorable_of_planeDrawing {V : Type*} [Finite V] {G : SimpleGraph V}
    (drawing : PlaneDrawing G) : G.Colorable 4 :=
  drawing.colorable fourColorTheorem

open Mettapedia.GraphTheory.FourColor
open GoertzelV24TwoEdgeCutMinimality
open SourceVertexCodeTrace TubeSlab.VertexTransfer

universe u
variable {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {RS : RotationSystem.{u, u, u} V E}

/-- The complete assembly retains an exact construction and its shared
colouring witnesses for every source spherical cubic map. -/
theorem supported_source_construction (hclass : BridgelessSphericalCubicMapData RS) :
    ∃ trace : VertexCodeTrace.Trace 0,
      Nonempty (VertexCodeSourceGeometry.Model trace.realize
        (terminalCoordinates (RS := RS) completeOrder visited_complete)) ∧
      Fintype.card trace.Vertex = Fintype.card V ∧
      VertexConstructionGSLT.colouring.Supports (VertexConstructionGSLT.route trace)
        Fin.elim0 Fin.elim0 :=
  SourceConstruction.supported_construction_of_unavoidability no_minimalCounterExample hclass

theorem supported_source_sweep (hclass : BridgelessSphericalCubicMapData RS)
    (order : List V) (distinct : order.Nodup) (nonempty : order ≠ [])
    (cover : ∀ v, visited order v) :
    VertexConstructionGSLT.colouring.Supports
      (VertexConstructionGSLT.route (encodeClosed hclass.spherical.cubic
        hclass.vertexRotationCyclic order distinct nonempty cover).trace) Fin.elim0 Fin.elim0 :=
  SourceConstruction.supported_sweep_of_unavoidability
    no_minimalCounterExample hclass order distinct nonempty cover

end FourColor.TriangleChainComplete
