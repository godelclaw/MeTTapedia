import MettapediaFourColor.LocalPortBridgePin
import MettapediaFourColor.LocalPortMomentNative
import MettapediaFourColor.LocalPortRegionSupply

/-!
# The adjacent sixes on the actual map

The common exterior has the eight positions required by the loop.
Only the final exclusion uses the reference induction to colour the
strictly smaller contraction.
-/
namespace FourColor.Augment.Local.Port.Dual.PlanarCuts.Bridge.Native
open Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open MinimalExceptionalEmbedding (graph rotation)
open FourColor.Augment.Local.Port.Wheel.Native ExceptionalCoreOrientation

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance bridgeNeighbours {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sm : GraphBackedVertexMinimalTaitCounterexample D)
  {z : Fin 8 → Face D} {x y h j : Face D}

theorem disk (f : Rows (rotation D sm) h j x y z) :
    PlanarCuts (erase (graph D sm) (inside h j x y)) z := by
  have geo := geometry D sm
  refine Moment.Native.planar_disk D sm (h := h) (.inl rfl) (f.hub.spoke 1)
    ?_ (f.distinct geo) (by decide +kernel) (f.far geo) f.sector
    (fun _ _ _ => f.account)
  rintro _ (rfl|rfl|rfl|rfl)
  exacts [.inl rfl,.inr (f.hub.spoke 1),.inr (f.hub.spoke 0),.inr (f.hub.spoke 2)]

theorem colour {r : Fin 6 → Face D} (row : RimAt (rotation D sm) h r)
    (sx : (graph D sm).degree (r 0) = 5)
    (sj : (graph D sm).degree (r 1) = 6)
    (sy : (graph D sm).degree (r 2) = 5)
    (small : Region.Supply (graph D sm)) :
    ∃ q, Vertex.Proper (graph D sm) q := by
  obtain ⟨_,f⟩ := glue (geometry D sm) row sx sj sy
  exact f.finish (geometry D sm) (EvenWheelExteriorConnected.ambient_connected D sm)
    small (disk D sm f)

end
end FourColor.Augment.Local.Port.Dual.PlanarCuts.Bridge.Native

namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence ReferenceEvenWheelExclusion
open MinimalExceptionalEmbedding (rotation)
open EvenWheelBoundaryReading (Index petal)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
local instance bridgeEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance bridgeAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance bridgeN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance bridgeF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _
open FourColor.Augment.Local.Port.Dual

theorem no_bridge {h : Face (original A small pt)} {r : Fin 6 → Face (original A small pt)}
    (row : Moment.RimAt (rotation (original A small pt) (native A small pt)) h r)
    (sx : (dualGraph A small pt).degree (r 0) = 5)
    (sj : (dualGraph A small pt).degree (r 1) = 6)
    (sy : (dualGraph A small pt).degree (r 2) = 5) : False := by
  obtain ⟨q,ok⟩ := PlanarCuts.Bridge.Native.colour (original A small pt) (native A small pt)
    row sx sj sy (Region.supply A small pt)
  exact Moment.Native.impossible (original A small pt) (native A small pt) q ok

end
end FourColor.Augment.Local.Port.Wheel
