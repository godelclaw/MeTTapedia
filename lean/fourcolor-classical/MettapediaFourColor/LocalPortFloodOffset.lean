import MettapediaFourColor.LocalPortFloodSeparate

/-!
# Choosing the first edge of the repair around a pentagon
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

variable {f : Face D} {d : Fin 5 → G.Dart} (cy : Cycle D f d)

include cy in
theorem offset (a : Fin 5) (m : ℕ) :
    (advance D)^[m] (d a) = d (a + (m : Fin 5)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', ih,cy.next,Nat.cast_succ,add_assoc]

def flags (D : Data G) (d : Fin 5 → G.Dart) (i : Fin 5) : Bool :=
  decide (ShortFaces.across D.toRotationSystem (d i) = 5)

/-- Even when only a single pair of pentagons is specified,
the other incidences of this face determine the starting dart. -/
theorem separated_word : ∀ w : Fin 5 → Bool,
    w 0 = true → (∀ i, w i = true → w (i + 1) = false) →
    ∃ a : Fin 5,
      (∀ i : Index 0, w (a + -i) = true ↔ i.val < 1) ∨
      (∀ i : Index 0, w (a + -i) = true ↔ i = 0 ∨ i = 2) := by
  decide +kernel

include cy g sph in
theorem profile (low : ∀ i, ShortFaces.size D.toRotationSystem i ≤ 6)
    (a : Fin 5) (i : Index 0) {P : Prop} [Decidable P]
    (h : flags D d (a + -i) = true ↔ P) :
    ShortFaces.across D.toRotationSystem ((advance D)^[(-i).val] (d a)) =
      if P then 5 else 6 := by
  rw [offset D cy a,show ((-i).val : Fin 5) = -i by fin_cases i <;> rfl]
  unfold flags at h
  rw [decide_eq_true_eq] at h
  split
  · exact h.mpr ‹P›
  rename_i off
  have ne := mt h.mp off
  let v := outer D (d (a + -i))
  change ShortFaces.size D.toRotationSystem v ≠ 5 at ne
  change ShortFaces.size D.toRotationSystem v = 6
  have l := Contact.girth D sph g v
  have u := low v
  omega

end Flood

end
end FourColor.Augment.Local.Port.Height
