import MettapediaFourColor.StraightPoleContourTest
import MettapediaFourColor.StraightPoleBondGain

/-!
# Connected deletion supplies the interface law at each triangle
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

open Port.Dual.Moment.Chamber.Layer Port.Wheel.Parallel.Ternary.ThreeFives
open EvenWheelBoundaryReading
open Diameter Diameter.Barrier Port.Wheel.Parallel.Ternary

include g geo in
theorem triangle_integrates {d : (dual D sph).Dart} (h : TriangleAt R d) :
    Contour.Integrates (MultiArc.graph keep R d) := by
  let u := fun j : Index 0 => (dual D sph).degree (petal R d (-j)) - 4
  have low (j : Index 0) : 5 ≤ (dual D sph).degree (petal R d (-j)) := geo.minimum_degree _
  have pos (j) : 0 < u j := Nat.sub_pos_of_lt (low j)
  have same (j) (hj : keep j = false) : u j = ThreeFives.shell.width j := by
    unfold u
    rw [hidden_degrees h j hj,Nat.add_sub_cancel]
  obtain ⟨k,nz,T,eq,align⟩ := plan.fit u pos same
  have full (j) : (dual D sph).degree (petal R d (-j)) = T.width j + 4 := by
    rw [eq]
    exact (Nat.sub_add_cancel (le_trans (by decide : 4 ≤ 5) (low j))).symm
  exact multi_integrates D sph uniq g geo d align h.1 full

def LocalConflicts {U : Type} [Fintype U] [DecidableEq U] {J : SimpleGraph U} [J.LocallyFinite]
    (T : Data J) :=
  ∀ d : J.Dart, TriangleAt T d →
    ∃ b, TriangleRim T d b ∧
      let K := MultiArc.graph keep T d
      (∃ p, Vertex.Proper K p ∧ p ∘ b = w0 ∧ Junction K b p) ∧
      ∀ p, Vertex.Proper K p → p ∘ b = w0 →
        ∀ t i j u, Offered t i j → Bond K (b i) (b j) u → Barrier.Arc b u →
          Collision K p b u t

include g geo in
theorem local_conflicts (s : BondSupply R) : LocalConflicts R := by
  intro d h
  obtain ⟨b,rim,p,fail⟩ := s d h
  refine ⟨b,rim,p,fun f good home t i j u row cut arc => ?_⟩
  exact (odd_iff_collision (triangle_integrates D sph uniq g geo h)
    rim.ring rim.distinct good row.1).mp (fail f good home t i j u row cut arc)

end
end Sphere
end FourColor.Augment.Local.Straight
