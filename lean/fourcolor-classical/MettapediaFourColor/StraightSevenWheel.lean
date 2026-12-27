import MettapediaFourColor.StraightPoleOrient
import MettapediaFourColor.LocalPortFixedSeven
import MettapediaFourColor.LocalPortFloodDivide

/-!
# The seven-petal repair on the actual exterior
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


open Port.Wheel ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
variable {x y z : Face D} {p : Face D → Ink}

include g geo in
theorem seven_route (dx : (H).degree x = 7) (xy : (H).Adj x y)
    (xz : (H).Adj x z) (yz : (H).Adj y z)
    (dy : (H).degree y = 5) (dz : (H).degree z = 5)
    (low : ∀ t, (H).Adj x t → (H).degree t ≤ 6)
    (ok : Vertex.Proper (Wheel.puncture H x) p) :
    ∃ q, Vertex.Route (Wheel.puncture H x) p q ∧ Vertex.Proper H q := by
  obtain ⟨d,rfl,fst,snd⟩ := Surround.turn_pair geo dx xy xz yz dy dz
  refine wheel_route D sph uniq g geo Parallel.Fixed.seven_order
    Parallel.Fixed.seven_repair d dx ?_ ok
  intro i
  by_cases e : i = 0
  · subst i
    rw [neg_zero]
    exact fst.le
  by_cases t : i = 1
  · subst i
    exact snd.le
  have two : Parallel.Fixed.seven.width i = 2 := by
    fin_cases i <;> first | contradiction | rfl
  rw [two]
  exact low _ (petal_adjacent R d (-i))

variable (six : CubicDualInternallySixConnected G)
include g six

theorem seven_tait (dx : (H).degree x = 7) (xy : (H).Adj x y)
    (xz : (H).Adj x z) (yz : (H).Adj y z)
    (dy : (H).degree y = 5) (dz : (H).degree z = 5)
    (low : ∀ t, (H).Adj x t → (H).degree t ≤ 6)
    (fields : WheelFields H) : TaitColorable G := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  obtain ⟨p,h⟩ := fields ⟨(x,y),xy⟩
  have good : Vertex.Proper (Wheel.puncture H x) p :=
    fun _ _ a => h a.2.2 a.1 a.2.1
  obtain ⟨q,_,proper⟩ := seven_route D sph shared g ok dx xy xz yz dy dz low good
  exact Chamber.colour (D := D) (q := q) sph g
    (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩))

end
end Sphere
end FourColor.Augment.Local.Straight
