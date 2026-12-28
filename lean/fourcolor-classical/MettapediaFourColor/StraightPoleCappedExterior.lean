import MettapediaFourColor.LocalPortStairBack
import MettapediaFourColor.LocalPortStripHookBack
import MettapediaFourColor.LocalPortStripHookSupply
import MettapediaFourColor.StraightPoleLastRules
import MettapediaFourColor.StraightPoleStairAt
import MettapediaFourColor.LocalPortPlateExterior
import MettapediaFourColor.LocalPortStripTipSupply
import MettapediaFourColor.LocalPortStripTurnSupply

/-!
# A pentagonal end supplies the exterior colouring in either orientation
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
open BentStrip Port.Height PlanarCuts
include g geo

theorem capped_tait {P : Plate} {z : P.Label → Face D}
    (start : EraseLow H ∨ ¬CrowdedHigh H) (cov : Covered H)
    (h : Plate.Chart P R z) (room : P.Boundary)
    (connected : ∀ i j : P.Cell, Relation.ReflTransGen (fun c d => P.AtCell c (P.base d)) i j)
    (inside : twoInside P) (c : P.Cell) (five : P.count c = 5)
    (small : ∀ i : P.Cell, P.count i ≤ 6)
    (repair : Divides (P.chartGraph H z) (z ∘ P.rim) →
      ∀ {q}, Vertex.Proper (P.chartGraph H z) q →
        ∃ f, Vertex.Route (P.chartGraph H z) q f ∧ Vertex.Proper H f) :
    TaitColorable G := by
  have exists_field : ∃ q, Vertex.Proper (P.chartGraph H z) q := by
    rcases start with erase|clear
    · obtain ⟨j,_,_,e,_⟩ := inside c
      have low := (h.size j).trans_le (small j)
      obtain ⟨a,adj,high⟩ := cov ((h.size c).trans five) (h.adj e) low
      obtain ⟨q,proper⟩ := erase high adj.symm low
      exact ⟨q,fun _ _ l => proper l.2.2 (fun t => l.1 ⟨j,t.symm⟩) (fun t => l.2.1 ⟨j,t.symm⟩)⟩
    exact chart_field geo (actual D sph uniq g geo) clear h room inside c
  obtain ⟨_,field⟩ := exists_field
  obtain ⟨f,_,proper⟩ := repair (plate_divides D sph uniq g geo h room connected) field
  have read : Moment.ReadsGraph D H := fun _ _ => Iff.rfl
  exact read.colour sph g proper

theorem capped_back {P : Plate} {z : P.Label → Face D}
    (start : EraseLow H ∨ ¬CrowdedHigh H) (cov : Covered H)
    (h : Plate.Chart P (Plate.reflect R) z) (m : P.mirrors) (room : P.back.Boundary)
    (connected : ∀ i j : P.back.Cell,
      Relation.ReflTransGen (fun c d => P.back.AtCell c (P.back.base d)) i j)
    (inside : twoInside P.back) (c : P.back.Cell) (five : P.back.count c = 5)
    (small : ∀ i : P.back.Cell, P.back.count i ≤ 6)
    (repair : Divides (P.chartGraph H z) (z ∘ P.rim) →
      ∀ {q}, Vertex.Proper (P.chartGraph H z) q →
        ∃ f, Vertex.Route (P.chartGraph H z) q f ∧ Vertex.Proper H f) :
    TaitColorable G := by
  apply capped_tait D sph uniq g geo start cov (h.backwards m) room connected inside c five small
  intro disk
  rw [Plate.back_graph]
  exact repair (Plate.back_disk disk)

end
end Sphere
end FourColor.Augment.Local.Straight
