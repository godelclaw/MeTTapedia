import MettapediaFourColor.StraightPoleTouching
import MettapediaFourColor.StraightPoleLoadBound
import MettapediaFourColor.StraightPoleMiddleGain

/-!
# An Euler obstruction with no charge at degree seven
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
variable {r : V → F2} {U : Finset V} (six : CubicDualInternallySixConnected G)

include g geo in
theorem fits_tait (fields : WheelFields H)
    {v} (h : FitsRim R v) : TaitColorable G := by
  obtain ⟨d,n,k,inst,L,_,hub,order,win,low⟩ := h
  obtain ⟨p,hp⟩ := fields d
  have ok : Vertex.Proper (Wheel.puncture H d.fst) p :=
    fun _ _ e => hp e.2.2 e.1 e.2.1
  obtain ⟨q,_,proper⟩ := wheel_route D sph uniq g geo order win d hub low ok
  exact Chamber.colour (D := D) (q := q) sph g
    (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩))

include g six

theorem twelve_left (fields : WheelFields H)
    (thin : Surround.Sparse H) (free : NoTriangle H) (fail : ¬TaitColorable G) :
    12 ≤ remaining H := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  have cov := covered D sph g six fields fail
  apply remaining_twelve (direction_balance D sph g six)
  intro v high
  refine load_bound ok cov thin (free v high) high ?_
    (fun s => fail (seven_colour D sph g six fields ⟨v,s⟩))
    (fun _ s => fail (fits_tait D sph shared g ok fields s))
  rintro hot ⟨w,e,large⟩
  exact fail (touching_tait D sph shared g ok fields cov thin high (free v high) e large hot)

theorem load_colour (clear : ¬CrowdedHigh H) (free : NoTriangle H)
    (small : remaining H < 12) : TaitColorable G := by
  by_contra no
  exact small.not_ge (twelve_left D sph g six (fields_from_geometry D sph g six (.inl clear))
    (uncrowded_sparse D sph g six clear no) free no)

variable (size : 20 ≤ Fintype.card V) (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
include size all

theorem load_gain (state : Narrow G r U) (free : NoTriangle H)
    (small : remaining H < 12) : ∃ q, Better G r q := by
  apply gain_of_tait g state
  by_contra no
  exact small.not_ge (twelve_left D sph g six (wheel_fields D sph g all)
    (sparse D sph g six size all no) free no)

end
end Sphere
end FourColor.Augment.Local.Straight
