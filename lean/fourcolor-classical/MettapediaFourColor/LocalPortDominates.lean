import MettapediaFourColor.LocalPortFootprint
import MettapediaFourColor.LocalPortSixHigh
import MettapediaFourColor.LocalPortArcRange

/-!
# Domination by the vertices of degree at least seven

Every vertex is on or inside a high rim. Each overlap of those
closed stars reduces by one the number of hexagons available.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence ReferenceEvenWheelExclusion
open MinimalExceptionalEmbedding (rotation)
open EvenWheelBoundaryReading (Index petal)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
local instance domRefEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance domRefAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance domRefN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance domRefF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _
open ReferenceCurvatureLocalization

theorem dominates (v : OrbitFace (original A small pt).toRotationSystem) :
    1 ≤ Budget.copies (dualGraph A small pt) v := by
  let G := dualGraph A small pt
  unfold Budget.copies
  split
  · omega
  rename_i low
  have min : 5 ≤ G.degree v := minimum_degree A small pt v
  obtain ⟨y,e,d⟩ : ∃ w, G.Adj v w ∧ 7 ≤ G.degree w := by
    rcases (show G.degree v = 5 ∨ G.degree v = 6 by change ¬7 ≤ G.degree v at low; omega)
      with h | h
    · exact high_neighbour A small pt v h
    exact six_high_neighbour A small pt v h
  exact Budget.one G v y e d

theorem six_account :
    12 + (Budget.sixes (dualGraph A small pt)).card +
      Budget.overlap (dualGraph A small pt) = 6 * highCount A small pt :=
  Budget.balance _ (minimum_degree A small pt) (fives_eq A small pt) (dominates A small pt)

theorem star_density :
    Fintype.card (OrbitFace (original A small pt).toRotationSystem) +
      Budget.overlap (dualGraph A small pt) + 36 ≤ 19 * highCount A small pt := by
  rw [Budget.footprint _ (dominates A small pt)]
  have up := curvature_limit A small pt
  unfold negativeCurvature at up
  unfold highCount at up ⊢
  omega

end
end FourColor.Augment.Local.Port.Wheel
