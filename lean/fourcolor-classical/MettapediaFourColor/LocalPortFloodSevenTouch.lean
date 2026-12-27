import MettapediaFourColor.LocalPortFloodClearFlags

/-!
# A single seven beyond the rim of two touching pentagons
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


variable (fields : WheelFields (dual D sph))

include g six fields in
theorem seven_touch {p : Face D} (five : ShortFaces.size D.toRotationSystem p = 5)
    (small : SmallBall (dual D sph) 2 p) (few : ¬Multiple (dual D sph) p)
    (clear : Moment.Chamber.LowFaces.Clear D) {e : G.Dart} (at_p : left D e = p)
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
  have near (a) : SmallBall (dual D sph) 2 (w a).fst := by
    change SmallBall (dual D sph) 2 (left D (d a))
    rwa [cy.mem]
  have sparse (a) : ¬Multiple (dual D sph) (w a).fst := by
    change ¬Multiple (dual D sph) (left D (d a))
    rwa [cy.mem]
  have shape {k : ℕ} [NeZero k] {L : Layout 0 k}
      (width : ∀ i, L.width i = 1 ∨ L.width i = 2)
      {a} (read : ReadsFlags L (flags D d) a) (i : Index 0) :
      (dual D sph).degree (petal (turn D sph u) (w a) (-i)) = L.width i + 4 := by
    unfold petal WheelNeighborhood.neighbor w
    rw [transport,dual_degree D sph u]
    exact read_near D sph g six cy small a width read i
  have finish {k : ℕ} [NeZero k] {L : Layout 0 k} (ord : L.Ordered)
      (play : Alternatives L) (width : ∀ i, L.width i = 1 ∨ L.width i = 2)
      {a} (read : ReadsFlags L (flags D d) a) : TaitColorable G :=
    solo_colour D sph u g six fields (w a) (near a) (sparse a) (size a) (shape width read)
      ord play
  obtain ⟨a,t|t|t|t⟩ := clear_flags _ one (read_clear D sph g cy five clear)
  · exact finish arcEight_order solo_triangle (by decide +kernel) t
  · exact finish Rim56556.order solo_three (by decide +kernel) t
  · exact finish Rim56666.order solo_one (by decide +kernel) t
  let geo := geometry D sph u g six
  have s := shape (L := Rim56566.shell) (by decide +kernel) t
  obtain ⟨v,solo⟩ := only_seven geo (w a) (size a) s Rim56566.order (near a) (sparse a)
  obtain ⟨c,_⟩ := solo_gap geo (w a) (size a) s (actual D sph u g geo) fields (near a) solo
    (divides D sph u g geo Rim56566.shell (w a) (size a) s Rim56566.order)
  apply Moment.Chamber.colour (D := D) (q := fun i => PhysicalKempeBoundary.palette (c i)) sph g
  exact fun l j => c.valid (show (dual D sph).Adj (left D l) (outer D l) from
    ⟨l,rfl,rfl⟩) (PhysicalKempeBoundary.palette.injective j)

end Flood

end
end FourColor.Augment.Local.Port.Height
