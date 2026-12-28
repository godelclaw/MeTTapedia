import MettapediaFourColor.StraightPolePersistField

/-!
# Realizing an arbitrary first vacancy with bounded changes of mark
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

open Surround Port.Wheel Surround.EndCount

open Chamber.Layer Chamber.Layer.Batch Port.Dual.Overlap

open Port.Dual.Persist
variable {x : Face D} {u v w : Face D → Ink} {n : ℕ} {f m : Ink}
variable {r : V → F2} {U : Finset V}

local notation "N" => SimpleGraph.neighborFinset (dual D sph) x

include g

theorem gain_schedule (state : Narrow G r U) (five : (H).degree x = 5)
    (steps : Persist.Walk H x N u n v) (last : Round (Hole H x) v w f)
    (miss : ∀ i ∈ N, w i ≠ m) :
    (∃ t, Better G r t) ∧ Vertex.Proper H (put x w m) ∧
    ∃ a, Blocks H x N u ((n-1)/2) a ∧
      ∃ y ∈ choices N a, (H).Adj x y ∧
        Defect H x y (put x a (a y)) ∧
        Vertex.Route (Spoke H x y) (put x a (a y)) (put x w m) := by
  have count : (N).card = 5 := (SimpleGraph.card_neighborFinset_eq_degree _ _).trans five
  obtain ⟨good,a,h,y,j,k,hp,path⟩ := schedule (neighbors D sph x) count steps last miss
  refine ⟨from_colour D sph g state good,good,a,h,y,j,k,?_,path⟩
  refine Persist.mark (neighbors D sph x) (fun _ _ z => ?_) j
  -- The start of the final block is a proper punctured field.
  have e := hp (hole_le z)
  simpa only [put,ite_eq_right z.2.1,ite_eq_right z.2.2] using e

theorem gain_vacancy (state : Narrow G r U) (five : (H).degree x = 5)
    (hp : Vertex.Proper (Hole H x) u) (sat : Saturated N u)
    (path : Vertex.Route (Hole H x) u v) (clear : ¬ Saturated N v) :
    ∃ t, Better G r t := by
  obtain ⟨_,_,_,_,_,a,b,c⟩ := (exit_iff hp sat).mpr ⟨v,path,clear⟩
  exact (gain_schedule D sph g state five a b c).1

end
end Sphere
end FourColor.Augment.Local.Straight
