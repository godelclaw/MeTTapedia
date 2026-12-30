import MettapediaFourColor.HexTurnPivot
import MettapediaFourColor.StraightHexSupply

/-!
# Branching transversals on the actual dual sphere
-/
namespace FourColor.Augment.Local.Straight
namespace Sphere
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
open SimpleGraphDartRotation ExceptionalCoreOrientation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open Port Port.Dual Port.Dual.Moment Port.Height.Flood Port.Wheel.Parallel
attribute [local instance] Classical.propDecidable perimeterNeighbours
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

open Surround

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (g : Geometry G) (six : CubicDualInternallySixConnected G)
include g six
local notation "H" => (dual D sph)
local notation "B" => (Port.Height.Flood.turn D sph (unique_edges D sph g (And.left six)))

open Vertex.Exchange Vertex.Exchange.Star.Double
open GoertzelV24TwoDefectParity

open HexTurn

variable {l r : Face D → F2} {s : V → F2} {U : Finset V}
  (state : Narrow G s U) (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)

theorem restore_web (a : HalfField H l 0) (b : HalfField H r 1)
    (thin : NoTriple H (Mark l r)) (low : Passages H l r) (ends : SingleEnd H l r) :
    ∃ p, Vertex.Proper H p ∧ Aligned H l r (fun x => (p x).1) := by
  have geo := geometry D sph (unique_edges D sph g six.1) g six
  have net : Web H l r := ⟨a.1,b.1,thin⟩
  obtain ⟨p,hp,u⟩ := net.merge geo low ends (pentagon_cuts D sph g six) a b
  exact ⟨p,fun _ _ e => hp _ e,u⟩

include state in
theorem web_gain (a : HalfField H l 0) (b : HalfField H r 1)
    (thin : NoTriple H (Mark l r)) (low : Passages H l r) (ends : SingleEnd H l r) :
    ∃ q, Better G s q := by
  obtain ⟨_,f,_⟩ := restore_web D sph g six a b thin low ends
  exact from_colour D sph g state f

include all in
theorem joint_colour (h : JointHits B) : ∃ p, Vertex.Proper H p := by
  by_cases k : ∀ i, ¬Plate.Twins H i
  · have geo := geometry D sph (unique_edges D sph g six.1) g six
    obtain ⟨p,f⟩ := h.complete geo (pentagon_cuts D sph g six) k
    exact ⟨p,fun _ _ e => f _ e⟩
  push Not at k
  obtain ⟨i,d⟩ := k
  exact four_twins D sph g six all d

include all state

theorem joint_gain (h : JointHits B) : ∃ q, Better G s q := by
  obtain ⟨_,f⟩ := joint_colour D sph g six all h
  exact from_colour D sph g state f

/-- At every obstructed pair, either a large site is missed, or a
large overlap is forced into a diamond or a convergence of paths. -/
theorem obstruction_at_overlap (fail : ¬∃ r, Better G s r)
    {S T : Face D → Prop} (a : Transversal H S) (b : Transversal H T) :
    (∃ i, 6 ≤ (H).degree i ∧ Miss S T i) ∨ ∃ i, Interference B S T i := by
  apply or_iff_not_imp_right.mpr
  intro no
  by_contra v
  apply fail
  refine joint_gain D sph g six state all ⟨_,_,a,b,?_,fun i h => no ⟨i,h⟩⟩
  intro i ne
  change (H).degree i ≠ 5 at ne
  have lo : 5 ≤ (H).degree i := (geometry D sph (unique_edges D sph g six.1) g six).minimum_degree i
  exact or_iff_not_imp_left.mpr fun k => Classical.byContradiction fun m =>
    v ⟨i,by omega,k,m⟩

end
end Sphere
end FourColor.Augment.Local.Straight
