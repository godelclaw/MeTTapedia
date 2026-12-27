import MettapediaFourColor.StraightPoleWingChart
import MettapediaFourColor.LocalPortWingsColour
import MettapediaFourColor.StraightCoupledWheel

/-!
# Positive large vertices touching another large vertex give a colouring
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


open Port.Wheel Surround
include g geo

theorem short_wing_tait (fields : WheelFields H) (h : ShortWing R) : TaitColorable G := by
  obtain ⟨d,L,hub,order,win,low⟩ := h
  obtain ⟨p,hp⟩ := fields d
  have ok : Vertex.Proper (Wheel.puncture H d.fst) p :=
    fun _ _ e => hp e.2.2 e.1 e.2.1
  obtain ⟨q,_,proper⟩ := wheel_route D sph uniq g geo order win d hub low ok
  exact Chamber.colour (D := D) (q := q) sph g
    (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩))

theorem touching_tait (fields : WheelFields H)
    (cov : Covered H) (sparse : Surround.Sparse H)
    {v w : Face D} (high : 7 ≤ (H).degree v) (apart : ApartAt H v)
    (vw : (H).Adj v w) (large : 7 ≤ (H).degree w)
    (hot : (H).degree v < (rim_fives H v).card + 6) : TaitColorable G := by
  have no := apart_no_fan geo cov sparse high apart
  obtain ⟨u,row⟩ := seven_row geo cov apart no vw large hot _ high rfl
  rcases open_wings geo cov apart vw large row with s|⟨x,b,c,t,m⟩
  · exact short_wing_tait D sph uniq g geo fields s
  obtain ⟨z,h,far⟩ := m.chart geo
  exact wings_tait D sph uniq g geo h fields far

end
end Sphere
end FourColor.Augment.Local.Straight
