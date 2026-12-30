import MettapediaFourColor.EdgeTurnIslandCount
import MettapediaFourColor.StraightHexTurnTiled

/-!
# Single-bit seams on the actual dual graph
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

theorem bit_tait {b : (H).Dart → F2} (h : EdgeTurn.Legal B b) : TaitColorable G := by
  obtain ⟨p,_⟩ := (EdgeTurn.legal_iff B (tiled_sphere D sph g six) b).mp h
  have inc : ReadsGraph D H := fun _ _ => Iff.rfl
  let c : Color ≃ Ink := Fintype.equivOfCardEq (by decide)
  exact inc.colour sph g (q := fun i => c (p i))
    (fun _ _ e eq => p.valid e (c.injective eq))

theorem island_tait (h : EdgeTurn.Triangulated H) : TaitColorable G := by
  have geo := geometry D sph (unique_edges D sph g six.1) g six
  have t := tiled_sphere D sph g six
  have a : ∀ v, 3 ≤ (H).degree v := fun v => le_trans (by decide : 3 ≤ 5) (geo.minimum_degree v)
  have islands := EdgeTurn.island_supply B t a geo.triangle_facial h
  exact bit_tait D sph g six ((EdgeTurn.passes _ (EulerianSphere.ofSimple _ t) _).mp
    (EdgeTurn.islands_local _ (EulerianSphere.ofSimple _ t) islands))

variable {s : V → F2} {U : Finset V} (state : Narrow G s U)
include state

theorem bit_gain {b : (H).Dart → F2} (h : EdgeTurn.Legal B b) : ∃ q, Better G s q :=
  gain_of_tait g state (bit_tait D sph g six h)

theorem island_gain (h : EdgeTurn.Triangulated H) : ∃ q, Better G s q :=
  gain_of_tait g state (island_tait D sph g six h)

end
end Sphere
end FourColor.Augment.Local.Straight
