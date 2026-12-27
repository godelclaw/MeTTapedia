import MettapediaFourColor.LocalPortFloodClusterRule

/-!
# Find the starting edge of a cluster by following its five flags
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

variable (low : ∀ i, ShortFaces.size D.toRotationSystem i ≤ 6)


def ReadsFlags {k : ℕ} [NeZero k] (L : Layout 0 k) (w : Fin 5 → Bool) (a : Fin 5) :=
  ∀ i : Index 0, w (a + -i) = true ↔ L.width i = 1

theorem cluster_flags : ∀ w : Fin 5 → Bool, w 0 = true → w 1 = true →
    ∃ a : Fin 5, ReadsFlags arcEight w a ∨ ReadsFlags Rim56556.shell w a ∨
      ReadsFlags arcSix w a ∨ ReadsFlags Rim55555.shell w a ∨
      (∀ i : Index 0, w (a + -i) = true ↔ i.val < 3) := by
  unfold ReadsFlags
  decide +kernel

include sph g six low in
theorem at_cluster {p : Face D} (five : ShortFaces.size D.toRotationSystem p = 5)
    (triple : AtTriple D p) : TaitColorable G := by
  obtain ⟨e,rfl,l,r⟩ := triple
  obtain ⟨d,cy,first⟩ := index (D := D) (m := e) (u := left D e) (k := 5) rfl five
  have one : flags D d 0 = true := by
    unfold flags
    rw [first,decide_eq_true_eq]
    exact l
  have two : flags D d 1 = true := by
    unfold flags
    rw [decide_eq_true_eq]
    have h : d 1 = advance D e := (cy.next 0).symm.trans (congrArg (advance D) first)
    rw [h]
    exact r
  have size (a) : ShortFaces.size D.toRotationSystem (left D (d a)) = 5 := by
    rw [cy.mem]
    exact five
  have finish {k : ℕ} [NeZero k] {L : Layout 0 k} (ord : L.Ordered) {A : Set (Fin k)}
      (test : ChainTest L A) (play : L.Strategy A) (width : ∀ i, L.width i = 1 ∨ L.width i = 2)
      {a} (read : ReadsFlags L (flags D d) a) : TaitColorable G := by
    refine cluster_rule D sph g six low (d a) (size a) L ord test play ?_
    intro i
    rw [profile D sph g cy low a i (read i)]
    rcases width i with eq|eq <;> rw [eq] <;> decide
  obtain ⟨a,t|t|t|t|t⟩ := cluster_flags _ one two
  · exact finish arcEight_order rim8_test tri_strategy (by decide +kernel) t
  · exact finish Rim56556.order rim7_test rim7_strategy (by decide +kernel) t
  · exact finish arcSix_order rim6_test four_strategy (by decide +kernel) t
  · exact finish Rim55555.order rim5_test rim5_strategy (by decide +kernel) t
  have h : Run D 3 (d a) := ⟨size a,fun i => profile D sph g cy low a i (t i)⟩
  exact run_colour D sph g six low (.inr h)

end Flood

end
end FourColor.Augment.Local.Port.Height
