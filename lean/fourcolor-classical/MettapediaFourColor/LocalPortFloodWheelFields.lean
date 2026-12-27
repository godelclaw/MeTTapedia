import MettapediaFourColor.LocalPortFloodFortClose
import MettapediaFourColor.LocalPortFloodSupplyCore

/-!
# A supplied opening provides one compatible exterior for the whole wheel
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Wheel

def WheelFields (H : SimpleGraph W) :=
  ∀ d : H.Dart, ∃ p : W → Ink, ∀ ⦃i j⦄, H.Adj i j →
    i ∉ Wheel.core H d.fst → j ∉ Wheel.core H d.fst → p i ≠ p j

def Startable (H : SimpleGraph W) [H.LocallyFinite] :=
  ¬CrowdedHigh H ∨ WheelFields H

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

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)
  (six : CubicDualInternallySixConnected G)

include g in
theorem wheel_fields (all : ∀ i j, G.Adj i j → ∃ f, FourColor.Augment.Local.Single G i j f) :
    WheelFields (dual D sph) := by
  intro d
  obtain ⟨m,site,_⟩ := d.adj
  obtain ⟨f,s⟩ := all _ _ m.adj
  obtain ⟨p,h⟩ := integrate D sph g (Port.entry s)
  refine ⟨p,?_⟩
  intro i j e a b
  apply h.proper (Port.entry s)
  apply disk_le (D := D) (m := m) (u := d.fst) site
  exact ⟨fun l => a (.inl l),fun l => b (.inl l),e.ne,e⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
