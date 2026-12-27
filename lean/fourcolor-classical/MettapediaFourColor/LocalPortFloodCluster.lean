import MettapediaFourColor.LocalPortFloodOffset

/-!
# A pentagon touching others must meet a triple in any remaining obstruction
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

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)
  (six : CubicDualInternallySixConnected G)

def AtTriple (f : Face D) :=
  ∃ e : G.Dart, left D e = f ∧ ShortFaces.across D.toRotationSystem e = 5 ∧
    ShortFaces.across D.toRotationSystem (advance D e) = 5

def Touching (e : G.Dart) :=
  ShortFaces.size D.toRotationSystem (left D e) = 5 ∧ ShortFaces.across D.toRotationSystem e = 5

variable (low : ∀ i, ShortFaces.size D.toRotationSystem i ≤ 6)

include sph g six low in
theorem unclustered {e : G.Dart} (pair : Touching D e)
    (open_end : ¬AtTriple D (left D e)) : TaitColorable G := by
  obtain ⟨d,cy,first⟩ := index (D := D) (m := e) (u := left D e) (k := 5) rfl pair.1
  have one : flags D d 0 = true := by
    unfold flags
    rw [first,decide_eq_true_eq]
    exact pair.2
  have sep (i) (m : flags D d i = true) : flags D d (i+1) = false := by
    unfold flags at m ⊢
    rw [decide_eq_true_eq] at m
    rw [decide_eq_false_iff_not]
    exact fun q => open_end ⟨d i,cy.mem i,m,by rw [cy.next]; exact q⟩
  have aim (a) : ShortFaces.size D.toRotationSystem (left D (d a)) = 5 := by
    rw [cy.mem]
    exact pair.1
  obtain ⟨a,t|t⟩ := separated_word _ one sep
  · have h : Run D 1 (d a) := ⟨aim a,fun i => profile D sph g cy low a i (t i)⟩
    exact run_colour D sph g six low (.inl h)
  have h : ApartRun D (d a) := ⟨aim a,fun i => profile D sph g cy low a i (t i)⟩
  exact apart_colour D sph g six low h

def Clustered := ∀ e : G.Dart, Touching D e → AtTriple D (left D e)

include sph g six low in
theorem clustered {r : V → F2} {U : Finset V} (state : Narrow G r U)
    (no : ¬∃ q, Better G r q) : Clustered D := by
  intro e pair
  by_contra off
  exact no (gain_of_tait g state (unclustered D sph g six low pair off))

end Flood

end
end FourColor.Augment.Local.Port.Height
