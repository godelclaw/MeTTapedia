import MettapediaFourColor.LocalPortFloodDivide
import MettapediaFourColor.LocalPortPlateSides

/-!
# Connected star charts give a connected inside region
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

open FourColor.Augment.Local.Port.Wheel.Parallel Plate
variable {P : Plate}

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)
  (geo : WheelGeometricDomain.Data (turn D sph uniq))
  {z : P.Label → Face D} (h : Chart P (turn D sph uniq) z)

include h in
theorem plate_inside (connected : ∀ i j : P.Cell, Relation.ReflTransGen (fun c d => P.AtCell c (P.base d)) i j)
    (x y : V) (s : zone D (P.support z) x)
    (t : zone D (P.support z) y) :
    (Cap.inside G (zone D (P.support z))).Reachable x y := by
  let I := P.support z
  have core (i : P.Cell) : I (z (P.base i)) := ⟨i,rfl⟩
  have link {i j : P.Cell} {m n : G.Dart} (a : left D m = z (P.base i))
      (b : left D n = z (P.base j)) (step : P.AtCell i (P.base j)) :
      (Cap.inside G (zone D I)).Reachable m.snd n.snd := by
    obtain ⟨e,u,v⟩ := h.adj step
    exact (zone_path (core i) a u).trans ((cross_edge (m := e)
      ⟨i,u.symm⟩ ⟨j,v.symm⟩).trans
        (zone_path (core j) (m := e.symm) v b))
  obtain ⟨m,rfl,i,u⟩ := s
  obtain ⟨n,rfl,j,v⟩ := t
  have a : left D m = z (P.base i) := u.symm
  have b : left D n = z (P.base j) := v.symm
  clear v
  induction connected i j generalizing n with
  | refl => exact zone_path (core _) a b
  | @tail j l _ step ih =>
    obtain ⟨e,r,s⟩ := h.adj step
    exact (ih e r).trans (link r b step)

end Flood
end
end FourColor.Augment.Local.Port.Height
