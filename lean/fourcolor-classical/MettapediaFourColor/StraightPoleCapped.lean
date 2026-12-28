import MettapediaFourColor.StraightPolePartnerGain
import MettapediaFourColor.LocalPortCappedSupply
import MettapediaFourColor.LocalPortFloodDivide

/-!
# A second pentagon across a hexagon side is enough
-/
namespace FourColor.Augment.Local.Straight
namespace Sphere
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SimpleGraphDartRotation ExceptionalCoreOrientation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open Port Port.Dual Port.Dual.Moment Port.Height.Flood

attribute [local instance] Classical.propDecidable perimeterNeighbours
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)
  (geo : WheelGeometricDomain.Data (Port.Height.Flood.turn D sph uniq))

local notation "H" => (dual D sph)
local notation "R" => (Port.Height.Flood.turn D sph uniq)


open Port.Wheel.Parallel RimWord Surround
variable {p t : Face D} {v : Fin 5 → Face D}
include g geo

theorem capped_route (pent : (H).degree p = 5) (row : RimAt R p v)
    (hex : ∀ i, (H).degree (v i) = 6)
    (dt : (H).degree t = 5) (nt : p ≠ t) (ha : (H).Adj (v 0) t) (hb : (H).Adj (v 1) t)
    {q : Face D → Ink} (start : Vertex.Proper (Wheel.puncture H p) q) :
    ∃ z : Fin 17 → Face D, Plate.Chart Capped.frame R z ∧ z 0 = p ∧
      ∃ f, Vertex.Route (Capped.frame.chartGraph H z) q f ∧ Vertex.Proper H f := by
  obtain ⟨z,chart,h,m⟩ := Capped.supply geo pent row hex dt nt ha hb
  refine ⟨z,chart,h,Capped.repair geo chart
    (plate_divides D sph uniq g geo chart Capped.room Capped.connected) ?_⟩
  have inside {x} (a : x ∈ Wheel.core H p) : Capped.frame.support z x := by
    rcases a with rfl|e
    · exact ⟨(0 : Fin 7),h⟩
    obtain ⟨i,rfl⟩ := row.covers e
    exact m i
  exact fun _ _ e => start ⟨mt inside e.1,mt inside e.2.1,e.2.2⟩

theorem capped_colour (fields : LowWheels H) (pent : (H).degree p = 5) (row : RimAt R p v)
    (hex : ∀ i, (H).degree (v i) = 6)
    (dt : (H).degree t = 5) (nt : p ≠ t) (ha : (H).Adj (v 0) t) (hb : (H).Adj (v 1) t) :
    TaitColorable G := by
  obtain ⟨q,start⟩ := fields (row.spoke 0) (hex 0).le
  obtain ⟨_,_,_,f,_,good⟩ := capped_route D sph uniq g geo pent row hex dt nt ha hb start
  have read : Moment.ReadsGraph D H := fun _ _ => Iff.rfl
  exact read.colour sph g good

end
end Sphere
end FourColor.Augment.Local.Straight
