import MettapediaFourColor.StraightPoleEnds
import MettapediaFourColor.LocalPortFloodDivide

/-!
# Two large faces of arbitrary sizes and separation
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
variable (six : CubicDualInternallySixConnected G)
include g six

/-- If neither of the low wheels works, Euler forces two pentagonal
rings. Keep the opposite pole, and replace the seam colours at once. -/
theorem poles {v w : Face D} (ne : v ≠ w)
    (hv : 7 ≤ (H).degree v) (hw : 7 ≤ (H).degree w)
    (all : ∀ a, 7 ≤ (H).degree a → a = v ∨ a = w) : TaitColorable G := by
  let u := unique_edges D sph g six.1
  let ok := geometry D sph u g six
  have fields := fields_from_geometry D sph g six (.inl (loose_of_pair v w all).uncrowded)
  by_contra no
  have cov := covered D sph g six fields no
  have h := rings ok cov all (two_cost D sph g six ne hv hw)
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := H) (v := v)).mp (by omega)
  let d : (H).Dart := ⟨(v,x),e⟩
  let n := (H).degree v - 5
  have deg : (H).degree d.fst = n + 5 := (Nat.sub_add_cancel (show 5 ≤ (H).degree v by omega)).symm
  have prof (i : Index n) : (H).degree (petal (Port.Height.Flood.turn D sph u) d (-i)) = 5 :=
    (h.pent _).mpr (.inl (petal_adjacent _ d _))
  obtain ⟨p,prop⟩ := fields d
  have good : Vertex.Proper (Wheel.puncture H d.fst) p :=
    fun _ _ a => prop a.2.2 a.1 a.2.1
  obtain ⟨full,_⟩ := restore_poles ok d deg prof h cov all hw good
  apply no
  apply Chamber.colour (D := D) (q := fun i => PhysicalKempeBoundary.palette (full i)) sph g
  exact fun l eq => full.valid (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩)
    (PhysicalKempeBoundary.palette.injective eq)

theorem at_most_two (few : ∀ v w, v ≠ w → 7 ≤ (H).degree v → 7 ≤ (H).degree w →
    ∀ a, 7 ≤ (H).degree a → a = v ∨ a = w) : TaitColorable G := by
  by_cases h : TwoLarge D sph
  · obtain ⟨v,w,ne,hv,hw⟩ := h
    exact poles D sph g six ne hv hw (few v w ne hv hw)
  exact at_most_one_large D sph g six h

end
end Sphere
end FourColor.Augment.Local.Straight
