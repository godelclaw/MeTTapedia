import MettapediaFourColor.LocalPortFloodFarGap

/-!
# Read and repair a short pentagon beside another pentagon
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


variable (space : Startable (dual D sph))

include g six space in
theorem light_touch {p : Face D} (five : ShortFaces.size D.toRotationSystem p = 5)
    (small : Light (dual D sph) p) {e : G.Dart} (at_p : left D e = p)
    (touch : ShortFaces.across D.toRotationSystem e = 5) : TaitColorable G := by
  let u := unique_edges D sph g six.1
  obtain ⟨d,cy,first⟩ := index (D := D) (m := e) (u := p) (k := 5) at_p five
  have one : flags D d 0 = true := by
    unfold flags
    rw [first,decide_eq_true_eq]
    exact touch
  let w (a) := wire D sph u (d a)
  have size (a) : (dual D sph).degree (w a).fst = 0 + 5 := by
    change (dual D sph).degree (left D (d a)) = 5
    rw [cy.mem,dual_degree D sph u]
    exact five
  have near (a) : Light (dual D sph) (w a).fst := by
    change Light (dual D sph) (left D (d a))
    rwa [cy.mem]
  have shape {k : ℕ} [NeZero k] {L : Layout 0 k}
      (width : ∀ i, L.width i = 1 ∨ L.width i = 2)
      {a} (read : ReadsFlags L (flags D d) a) (i : Index 0) :
      (dual D sph).degree (petal (turn D sph u) (w a) (-i)) = L.width i + 4 := by
    unfold petal WheelNeighborhood.neighbor w
    rw [transport,dual_degree D sph u]
    exact read_near D sph g six cy small.low a width read i
  have finish {k : ℕ} [NeZero k] {L : Layout 0 k} (ord : L.Ordered) {A : Set (Fin k)}
      (test : ChainTest L A) (play : L.Strategy A) (width : ∀ i, L.width i = 1 ∨ L.width i = 2)
      {a} (read : ReadsFlags L (flags D d) a) : TaitColorable G :=
    light_colour D sph u g six space (w a) (near a) (size a) (shape width read)
      ord test.test test.pins test.sides play
  obtain ⟨a,t|t|t|t|t|t|t⟩ := touched_flags _ one
  · exact finish arcEight_order rim8_test tri_strategy (by decide +kernel) t
  · exact finish Rim56556.order rim7_test rim7_strategy (by decide +kernel) t
  · exact finish arcSix_order rim6_test four_strategy (by decide +kernel) t
  · exact finish Rim55555.order rim5_test rim5_strategy (by decide +kernel) t
  · exact finish Rim55566.order three_run_test three_run_strategy (by decide +kernel) t
  · exact finish Rim56666.order one_run_test one_run_strategy (by decide +kernel) t
  let geo := geometry D sph u g six
  have s := shape (L := Rim56566.shell) (by decide +kernel) t
  obtain ⟨c,_⟩ := light_gap geo (w a) (size a) s (actual D sph u g geo) space (near a)
    (divides D sph u g geo Rim56566.shell (w a) (size a) s Rim56566.order)
  apply Moment.Chamber.colour (D := D) (q := fun i => PhysicalKempeBoundary.palette (c i)) sph g
  exact fun l j => c.valid (show (dual D sph).Adj (left D l) (outer D l) from
    ⟨l,rfl,rfl⟩) (PhysicalKempeBoundary.palette.injective j)

include g six space in
theorem distant_touch {p : Face D} (five : ShortFaces.size D.toRotationSystem p = 5)
    (small : SmallBall (dual D sph) 3 p) {e : G.Dart} (at_p : left D e = p)
    (touch : ShortFaces.across D.toRotationSystem e = 5) : TaitColorable G :=
  light_touch D sph g six space five (.inl small) at_p touch

end Flood

end
end FourColor.Augment.Local.Port.Height
