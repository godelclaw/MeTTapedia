import MettapediaFourColor.LocalPortFloodApart

/-!
# An actual pentagon meeting two nonconsecutive pentagons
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

open Rim56566

def ApartRun (e : G.Dart) : Prop :=
  ShortFaces.size D.toRotationSystem (left D e) = 5 ∧
  ∀ i : Index 0, ShortFaces.across D.toRotationSystem
    ((advance D)^[(-i).val] e) = if i = 0 ∨ i = 2 then 5 else 6

variable (low : ∀ i, ShortFaces.size D.toRotationSystem i ≤ 6)

include sph g six low

theorem apart_colour {e : G.Dart} (h : ApartRun D e) : TaitColorable G := by
  let u := unique_edges D sph g six.1
  let d := wire D sph u e
  have geo := geometry D sph u g six
  have upper (i) : (dual D sph).degree i ≤ 6 := by
    rw [dual_degree D sph u]
    exact low i
  have hd : (dual D sph).degree d.fst = 0 + 5 := by
    rw [dual_degree D sph u]
    exact h.1
  have profile : ∀ i : Index 0,
      (dual D sph).degree (petal (turn D sph u) d (-i)) = shell.width i + 4 := by
    intro i
    unfold petal WheelNeighborhood.neighbor d
    rw [transport,dual_degree D sph u]
    refine (h.2 i).trans ?_
    fin_cases i <;> rfl
  obtain ⟨p,_⟩ := gap_wheel geo d hd profile order (actual D sph u g geo)
    upper twoApart_pattern allowed solve (divides D sph u g geo shell d hd profile order)
  apply Moment.Chamber.colour (D := D) (q := fun i => PhysicalKempeBoundary.palette (p i)) sph g
  exact fun l w => p.valid (show (dual D sph).Adj (left D l) (outer D l) from
    ⟨l,rfl,rfl⟩) (PhysicalKempeBoundary.palette.injective w)

theorem apart_gain {e : G.Dart} (h : ApartRun D e) {r : V → F2} {U : Finset V}
    (state : Narrow G r U) : ∃ q, Better G r q :=
  gain_of_tait g state (apart_colour D sph g six low h)

end Flood

end
end FourColor.Augment.Local.Port.Height
