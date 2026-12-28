import MettapediaFourColor.StraightPoleStairAt
import MettapediaFourColor.LocalPortFloodDivide

/-!
# The supplied hexagon opening restores the four triangles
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


open Port.Wheel.Parallel RimWord Surround ExceptionalOverlap ExceptionalCoreCollision
variable {a z t : Face D}

include g in
theorem erase_single (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) : EraseLow H := by
  intro u v _ uv _
  obtain ⟨p,h⟩ := open_edge D sph g uv all
  refine ⟨p,?_⟩
  intro x y e b c eq
  exact (h.2 e eq).elim (fun k => c k.2) (fun k => b k.1)

include g geo in
theorem stair_colour (cov : Covered H) (alone : ApartBare H)
    (erase : EraseLow H) (high : 7 ≤ (H).degree a)
    (turn : Corner R a z t) (l : LastSite H z t) (s : SingleSite H a t) :
    TaitColorable G := by
  obtain ⟨k,chart,e⟩ := stair_at geo cov alone high turn l s
  obtain ⟨p,hp,zp,_⟩ := l
  obtain ⟨b,w⟩ := erase high turn.1 (bare_hex geo cov hp.1 hp.2 zp.symm).le
  have good : Vertex.Proper (Stair.frame.chartGraph H k) b :=
    fun _ _ h => w h.2.2 (fun n => h.1 ⟨(2 : Fin 6),e.trans n.symm⟩)
      (fun n => h.2.1 ⟨(2 : Fin 6),e.trans n.symm⟩)
  obtain ⟨f,_,proper⟩ := Stair.repair geo chart
    (plate_divides D sph uniq g geo chart Stair.room Stair.connected) good
  have read : Moment.ReadsGraph D H := fun _ _ => Iff.rfl
  exact read.colour sph g proper

end
end Sphere
end FourColor.Augment.Local.Straight
