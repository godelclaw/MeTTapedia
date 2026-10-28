import MettapediaFourColor.SkeletonCatalogueSound
import MettapediaFourColor.Orbit9Assembly
import FourColor.Present5
import FourColor.Present6
import MettapediaFourColor.Sector7Coverage
import FourColor.Present8

/-!
# The complete classical theorem with a shared prescribed-degree repair

All 633 coverage entries, 32 rules and the existing wheel and diamond
replacements remain. R080 now shares R095's contraction certificate through
boundary-triangle descent. R405, R415 and R421 share R448's contract
through two independently deletable ears. Fifteen skeleton classes share native base
contractions by the same law; 533 original certificates remain.
An exact dependency comparison checks this count separately.

The classical mathematics is due to Robertson, Sanders, Seymour and Thomas,
Gonthier and Werner, and Chris Emery. No new unavoidable set is asserted.
-/

namespace FourColor.SkeletonComplete

theorem no_minimalCounterExample {D : Type} [Finite D] (G : Hypermap D) :
    ¬ G.MinimalCounterExample :=
  Hypermap.not_minimalCounterExample SkeletonCatalogueSound.redpart_sound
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

end FourColor.SkeletonComplete
