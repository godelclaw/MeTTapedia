import MettapediaFourColor.LocalPortTrinityReturn
import MettapediaFourColor.StraightTrinity

/-!
# A single pentagonal triangle opposite a pair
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

include g geo


variable {h j w x u v t : Face D}

theorem trinity_hook_repair (c : Trinity.Hook H h j w x u v t) :
    ∃ a, (H).Adj h a ∧ ∀ p, Defect H h a p →
      ∃ q, Vertex.Route (erase H (Trinity.seven h j w x u v t)) p q ∧ Vertex.Proper H q :=
  c.repair (basic_atlas D sph uniq g geo) (trinity_cuts D sph uniq g geo)
    (opposite_cuts D sph uniq g)

theorem trinity_hook_gain {r : V → F2} {U : Finset V} (state : Narrow G r U)
    (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (c : Trinity.Hook H h j w x u v t) : ∃ q, Better G r q := by
  obtain ⟨_,edge,fix⟩ := trinity_hook_repair D sph uniq g geo c
  obtain ⟨_,start⟩ := open_edge D sph g edge all
  obtain ⟨_,_,good⟩ := fix _ start
  exact from_colour D sph g state good

end
end Sphere
end FourColor.Augment.Local.Straight
