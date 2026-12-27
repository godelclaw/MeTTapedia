import MettapediaFourColor.LocalPortFloodStepRound

/-!
# Propagation along the whole link of an isolated large face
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


theorem link_propagation {W : Type} {H : SimpleGraph W} [H.LocallyFinite] [Finite W]
    {R : Data H} (geo : WheelGeometricDomain.Data R) {p v : W}
    {P : W → Prop} (start : P p) (e : H.Adj v p)
    (step : ∀ i j, H.Adj v i → H.Adj v j → H.Adj i j → P i → P j) :
    ∀ x, H.Adj v x → P x := by
  let k := H.degree v
  have : NeZero k := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 5) (geo.minimum_degree v))⟩
  obtain ⟨z,r,first⟩ := Moment.RimAt.around geo (show H.degree v = k from rfl) e
  have walk (n : ℕ) : P (z (n : Fin k)) := by
    induction n with
    | zero => simpa only [Nat.cast_zero,first] using start
    | succ n ih =>
      rw [Nat.cast_succ]
      exact step _ _ (r.spoke _) (r.spoke _) (r.edge geo.triangular _) ih
  intro x adj
  obtain ⟨i,rfl⟩ := r.covers adj
  simpa only [Fin.cast_val_eq_self] using walk i.val

include g six fields in
theorem entire_link {v p : Face D} (five : (dual D sph).degree p = 5)
    (link : (dual D sph).Adj v p) (ball : ExceptBall (dual D sph) v 5 v)
    (no : ¬TaitColorable G) :
    ∀ y, (dual D sph).Adj v y → (dual D sph).degree y = 5 := by
  let geo := geometry D sph (unique_edges D sph g six.1) g six
  apply link_propagation geo (P := fun x => (dual D sph).degree x = 5) five link
  intro i j e f b h
  by_contra x
  exact no (touching_transition D sph g six fields h e.symm b f x (ball.step e))

include g six fields in
theorem mixed_link {v p y : Face D} (five : (dual D sph).degree p = 5)
    (link : (dual D sph).Adj v p) (other : (dual D sph).Adj v y)
    (wide : (dual D sph).degree y ≠ 5) (ball : ExceptBall (dual D sph) v 5 v) :
    TaitColorable G := by
  by_contra no
  exact wide (entire_link D sph g six fields five link ball no y other)

include g six in
theorem sole_high_mixed {v p y : Face D} (five : (dual D sph).degree p = 5)
    (link : (dual D sph).Adj v p) (other : (dual D sph).Adj v y)
    (wide : (dual D sph).degree y ≠ 5)
    (major : ∀ a, 7 ≤ (dual D sph).degree a → a = v) : TaitColorable G :=
  mixed_link D sph g six (fields_from_geometry D sph g six (.inl (one_large major)))
    five link other wide (ExceptBall.of_global major)

end Flood

end
end FourColor.Augment.Local.Port.Height
