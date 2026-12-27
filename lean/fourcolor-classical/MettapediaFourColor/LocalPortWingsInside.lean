import MettapediaFourColor.LocalPortFloodDivide
import MettapediaFourColor.LocalPortWingsRim

/-!
# The two wings share one connected inside region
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

include h in
theorem wings_inside (x y : V) (s : zone D (support z) x)
    (t : zone D (support z) y) :
    (Cap.inside G (zone D (support z))).Reachable x y := by
  let I := support z
  have core (i : Cell) : I (z (Wings.base i)) := ⟨i,rfl⟩
  have link {i j : Cell} {m n : G.Dart} (a : left D m = z (Wings.base i))
      (b : left D n = z (Wings.base j)) (step : AtCell i (Wings.base j)) :
      (Cap.inside G (zone D I)).Reachable m.snd n.snd := by
    obtain ⟨e,u,v⟩ := h.adj step
    exact (zone_path (core i) a u).trans ((cross_edge (m := e)
      ⟨i,u.symm⟩ ⟨j,v.symm⟩).trans
        (zone_path (core j) (m := e.symm) v b))
  have edge := h.adj (show AtCell 0 (Wings.base 1) from by decide +kernel)
  obtain ⟨r,l,p⟩ := edge
  have q : left D r.symm = z (Wings.base 1) := p
  have pq := link l q (by decide +kernel)
  have both_cells : ∀ i, i = 0 ∨ i = 1 ∨ AtCell 0 (Wings.base i) ∨ AtCell 1 (Wings.base i) := by
    decide +kernel
  suffices ∀ v, zone D I v → (Cap.inside G (zone D I)).Reachable r.snd v from
    (this x s).symm.trans (this y t)
  rintro v ⟨e,rfl,i,hi⟩
  rcases both_cells i with rfl|rfl|a|a
  · exact zone_path (core 0) l hi.symm
  · exact pq.trans (zone_path (core 1) q hi.symm)
  · exact link l hi.symm a
  · exact pq.trans (link q hi.symm a)

end Flood
end
end FourColor.Augment.Local.Port.Height
