import MettapediaFourColor.LocalPortWingsDivide
import MettapediaFourColor.LocalPortWingsRoute
import MettapediaFourColor.LocalPortFloodWheelFields

/-!
# One puncture starts the joint repair on the sphere
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open EvenWheelBoundaryReading
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

attribute [local instance] perimeterNeighbours
open FourColor.Augment.Local.Port.Wheel

open FourColor.Augment.Local.Port.Wheel.Parallel Wings

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)
  (geo : WheelGeometricDomain.Data (turn D sph uniq))
  {z : Label → Face D} (h : Chart (turn D sph uniq) z)

local notation "H" => (dual D sph)

include g h geo in
theorem wings_tait (fields : WheelFields H)
    (far : ∀ t : (H).Walk (z 9) (z 14), 4 ≤ t.length) : TaitColorable G := by
  let d : (H).Dart := ⟨(z 0,z 1),h.adj (show AtCell 0 1 from by decide +kernel)⟩
  have hide {v} (m : v ∈ Wheel.core H d.fst) : support z v := by
    rcases m with e|a
    · exact ⟨0,e.symm⟩
    obtain ⟨i,rfl⟩ := h.cover geo (c := 0) a
    have central : ∀ i, ∃ c, Wings.tip 0 i = Wings.base c := by decide +kernel
    obtain ⟨c,u⟩ := central i
    exact ⟨c,congrArg z u.symm⟩
  obtain ⟨p,hp⟩ := fields d
  have ok : Vertex.Proper (chartGraph H z) p :=
    fun _ _ e => hp e.2.2 (fun m => e.1 (hide m)) (fun m => e.2.1 (hide m))
  have inj := h.inj geo far
  obtain ⟨q,_,proper⟩ := h.route geo inj (wings_divides D sph uniq g geo h inj) ok
  exact Moment.Chamber.colour (D := D) (q := q) sph g
    (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩))

end Flood
end
end FourColor.Augment.Local.Port.Height
