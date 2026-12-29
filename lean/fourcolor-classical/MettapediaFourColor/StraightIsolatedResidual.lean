import MettapediaFourColor.StraightIsolatedReference
import MettapediaFourColor.StraightPolePersistRemaining

/-!
# Concentrating the remaining exchange on touching pentagons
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


open GoertzelV24SimpleGraphTaitBridge ReferenceEvenWheelExclusion
open GoertzelV24StellarTaitReduction
open ReferenceRotationRealization (sourceMap_admitted)
local instance (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj := Classical.decRel _

/-- Only the maps with five disjoint pairs require a further exchange.
At the minimal map we can also exclude every diamond requiring the
contraction colouring. -/
def TouchingRemaining : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
    (six : CubicDualInternallySixConnected G), 20 ≤ Fintype.card V → ∀ g : Geometry G,
    (∀ i j, G.Adj i j → ∃ f, Single G i j f) →
    ContourSupply (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) →
    LockedMarks D sph → LockedTriples D sph → Persistent D sph →
    Toll.Contacts (dual D sph) →
    Toll.NoDiamond (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) →
    ∀ r U, Residual G (FourColor.Augment.Local.around D) r U → ∃ q, Better G r q

/-- At the same minimal object all constraints, including the contact,
are furnished before demanding any new exchange. -/
theorem no_minimal_touching (step : TouchingRemaining)
    {B : Type} [Finite B] (A : Hypermap B) : ¬A.MinimalCounterExample := by
  intro small
  cases isEmpty_or_nonempty B with
  | inl empty =>
    exact small.noncolorable ⟨fun _ => 0, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  | inr ne =>
    let := Fintype.ofFinite B
    let pt := Classical.choice ne
    let D := original A small pt
    let sm := native A small pt
    let sph := sm.toBridgelessSphericalCubicMapData
    have g := geometry_of_minimal D sm
    have six := cubicDualInternallySixConnected_of_vertexMinimalTaitCounterexample D sm
    have all := fun i j (e : _) => single_of_minimal D sm (x := i) (y := j) e
    have nt := graphBackedVertexMinimalTaitCounterexample_not_graphTaitColorable D sm
    obtain ⟨i,j,k,l,m,rim⟩ := has_rim D sph g
    obtain ⟨_,field⟩ := all l m rim.lm
    obtain ⟨p,U,n,least⟩ := narrow_of_rim D sph g rim field nt
    have fail : ¬∃ q, Better
        (rotationPrimalGraph (ReferenceRotationRealization.minimalRotation A small pt)) p q := by
      rintro ⟨q,a,b⟩
      obtain ⟨price,tie⟩ := least.block a
      exact b.elim price.not_gt fun r => (tie r.1.symm).not_gt r.2
    have state := residual D sph g six.1 all n fail
    rcases persist_or_gain D sph g n all with done|joint
    · exact fail done
    let uniq := unique_edges D sph g six.1
    exact fail (step _ D sph six (twenty_of_minimal D sm) g all
      (contour_supply D sph g six (erase_single D sph g all) nt)
      (mark_locks D sph g all nt)
      (triple_locks D sph uniq g (geometry D sph uniq g six) all nt) joint
      (five_contacts A small pt) (fun _ _ => Port.Wheel.no_bridge A small pt) p U state)

/-- The return to arbitrary spheres uses the combinatorial induction
of Gonthier and Werner in Emery's port. No completed theorem enters. -/
theorem touching_iff : ResidualGain ↔ TouchingRemaining := by
  constructor
  · intro step _ _ _ G _ D sph six size g all _ _ _ _ _ _
    exact step G D sph six size g all
  intro step
  apply residualGain_iff_spherical_tait.mpr
  intro V E _ _ _ _ rs sphere
  obtain ⟨k,hk⟩ := Hypermap.fourColorable_of_no_minimalCounterExample
    (no_minimal_touching step) (SourceConstruction.sourceMap rs)
    (sourceMap_admitted rs sphere).1.1
  exact ⟨SourceConstruction.taitColoring sphere.spherical.cubic sphere.vertexRotationCyclic hk,
    SourceConstruction.taitColoring_nonzero sphere.spherical.cubic sphere.vertexRotationCyclic hk⟩

theorem persist_of_touching (h : TouchingRemaining) : PersistRemaining :=
  persist_iff.mp (touching_iff.mpr h)

theorem onePair_of_touching (h : TouchingRemaining) : OnePair :=
  onePair_of_residual (touching_iff.mpr h)

theorem fourColor_of_touching (h : TouchingRemaining) : FourColorTheorem :=
  fourColorTheorem_of_unavoidability (no_minimal_touching h)

theorem drawing_of_touching (h : TouchingRemaining) {W : Type*} [Finite W] {H : SimpleGraph W}
    (d : PlaneDrawing H) : H.Colorable 4 :=
  d.colorable (fourColor_of_touching h)

end
end Sphere
end FourColor.Augment.Local.Straight
