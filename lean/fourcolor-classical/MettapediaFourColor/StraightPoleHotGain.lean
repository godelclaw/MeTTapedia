import MettapediaFourColor.StraightPoleHotCover
import MettapediaFourColor.LocalPortFloodDivide

/-!
# Five steps between companions suffice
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

open Port.Wheel Surround ExceptionalOverlap EvenWheelBoundaryReading
variable {r : V → F2} {U : Finset V} {x : Face D} {p : Face D → Ink}

include g geo in
theorem hot_route (profile : HotRim R x) (ok : Vertex.Proper (Wheel.puncture H x) p) :
    ∃ q, Vertex.Route (Wheel.puncture H x) p q ∧ Vertex.Proper H q := by
  obtain ⟨d,n,k,inst,L,rfl,h,num,win,low⟩ := fit_hot geo profile
  exact wheel_route D sph uniq g geo num win d h low ok

variable (six : CubicDualInternallySixConnected G)
include g six

theorem hot_tait (fields : WheelFields H)
    (profile : HotRim (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) x) :
    TaitColorable G := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  obtain ⟨d,hd⟩ : ∃ d : (H).Dart, d.fst = x := by
    obtain ⟨d,_,a,_⟩ := profile
    exact ⟨d,a⟩
  subst x
  obtain ⟨p,h⟩ := fields d
  have good : Vertex.Proper (Wheel.puncture H d.fst) p :=
    fun _ _ a => h a.2.2 a.1 a.2.1
  obtain ⟨q,_,proper⟩ := hot_route D sph shared g ok profile good
  exact Chamber.colour (D := D) (q := q) sph g
    (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩))

theorem five_apart_colour (s : Separated H 4) : TaitColorable G := by
  by_contra no
  have large : 12 ≤ shortCost H :=
    le_of_not_gt fun t => no (short_colour D sph g six s t)
  obtain ⟨v,m⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 6) (six_due large))
  obtain ⟨u,t⟩ := Finset.mem_filter.mp m
  exact no (hot_tait D sph g six (fields_from_geometry D sph g six (.inl s.clear))
    (short_profiles D sph g six s no u t))

theorem five_apart_gain (state : Narrow G r U) (s : Separated H 4) :
    ∃ q, Better G r q :=
  gain_of_tait g state (five_apart_colour D sph g six s)

end
end Sphere
end FourColor.Augment.Local.Straight
