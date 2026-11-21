import MettapediaFourColor.OriginalLowOddAncestry
import MettapediaFourColor.NativeSourceNormalization
import MettapediaFourColor.NativeParallelConnectedFibres
import MettapediaFourColor.OriginalWheelConnectedFibres

/-!
# Exact original readback through low-defect native operations

The source labels retained by core folds, two-star cleanup and parallel
caps are the same labels used by their graph quotients. This connects the
low-odd ancestry invariant to the actual original vertices. The initial
normalized wheel supplies the readback without any colouring hypothesis.
-/
namespace FourColor.OriginalLowOddTransport
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {X V E : Type}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph X} [G.LocallyFinite]
  (R : RotationSystem.{0, 0, 0} V E)

section Four
open EulerianFourStar
variable (d : R.D) (geometry : Geometry R) (four : degree R (R.vertOf d) = 4)
  (minimum : ∀ v, 3 ≤ degree R v) (legal : LegalPair R d)
local notation "c" => neighbour R d 0
local notation "Q" => vertexLabel R d legal

theorem four_readback (A : OriginalLowOddAncestry.Data G R c) (q : X → V)
    (old : ∀ v, v ≠ c → q (A.vertex v) = v) :
    ∀ v, v ≠ Q c → (Q ∘ q) ((A.fourStep d geometry four minimum legal).vertex v) = v := by
  intro v away
  change Q (q (A.vertex v.val)) = v
  rw [old v.val (NativeCoreFourUpper.original_away R d legal v away)]
  exact Subtype.ext (label_retained R d v)
end Four

section Two
open EulerianTwoStar
variable (d : R.D) (geometry : Geometry R) (two : degree R (R.vertOf d) = 2)
  (nonbase : 3 < Fintype.card V)
local notation "c" => R.vertOf (R.alpha d)
local notation "Q" => projectVertex R d geometry two nonbase

theorem two_readback (A : OriginalLowOddAncestry.Data G R c) (q : X → V)
    (old : ∀ v, v ≠ c → q (A.vertex v) = v) :
    ∀ v, v ≠ Q c → (Q ∘ q) ((A.twoStep d geometry two nonbase).vertex v) = v := by
  intro v away
  change Q (q (A.vertex v.val)) = v
  rw [old v.val (NativeCoreTwoUpper.original_away R d geometry two nonbase v away)]
  exact NativeSourceNormalization.two_retained R d geometry two nonbase v
end Two

section Cap
open GoertzelV24FaceOrbitIncidence NativeParallelCutSides NativeParallelCapGeometry
open NativeParallelCapTriangles ReferenceRotationRealization
variable (a b : R.D) (source : R.vertOf a = R.vertOf b)
  (target : R.vertOf (R.alpha a) = R.vertOf (R.alpha b))
  (geometry : Geometry R) (side : OrbitFace R → Prop)
  (separates : NativeFaceSideRotation.Cut R side (cut R a b))
  (different : R.edgeOf a ≠ R.edgeOf b)
  (F : NativeParallelCapGeometry.Form R a b side separates)
local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq
variable (outer : F.Dart)
local notation "L" => labels R a b geometry side separates F
local notation "c" => NativeParallelCapTriangles.core R a b geometry side separates F
local notation "Q" => NativeParallelCapQuotient.collapse R a b geometry side separates F

theorem cap (A : OriginalLowOddAncestry.Data G R (R.vertOf a))
    (upper : ∀ v, v ≠ R.vertOf a → degree R v ≤ 6) (q : X → V)
    (old : ∀ v, v ≠ R.vertOf a → q (A.vertex v) = v) :
    ∀ v, v ≠ c → (Q ∘ q)
      ((A.capStep a b source target geometry side separates different F outer upper).vertex v) =
        v := by
  intro v away
  have oldAway : L v ≠ R.vertOf a := by
    intro same
    exact away (labels_injective R a b geometry side separates F
      (same.trans (label_core R a b geometry side separates F).symm))
  change Q (q (A.vertex (L v))) = v
  rw [old (L v) oldAway]
  exact NativeParallelCapQuotient.retained R a b geometry side separates F v
end Cap
end
end FourColor.OriginalLowOddTransport

namespace FourColor.OriginalWheelLowOddSource
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness ReferenceRotationRealization CoreWheelFacialParity

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
  (rotation : Data G) (geometry : WheelGeometricDomain.Data rotation)
  {n : ℕ} (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : EvenWheelBoundaryReading.Index n,
    G.degree (EvenWheelBoundaryReading.petal rotation d i) = 6)
  (even : Even (n + 5))
  (F : CoreWheelFacialNormalization.Form rotation geometry d degree profile even)
local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq
variable (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6) (outer : F.Dart)
  (core : Orbit F.map.node)
  (atCore : NativeWheelCurvature.labels rotation geometry d degree profile even
      F.toForm sphere core =
    CoreWheelRemote.quotient (CoreWheelEntry.occurrence rotation geometry d degree profile even)
      (CoreWheelEntry.occurrence rotation geometry d degree profile even).hub)

local notation "A" => OriginalLowOddAncestry.of_exact G _ core
  (OriginalWheelOddAncestry.data rotation geometry d degree profile even F sphere degrees
    outer core atCore)
local notation "Q" => OriginalWheelSourceImage.quotient
  rotation geometry d degree profile even F.toForm sphere

theorem readback (v : Orbit F.map.node) : Q ((A).vertex v) = v := by
  change (NativeWheelCurvature.labels rotation geometry d degree profile even F.toForm sphere).symm
    (CoreWheelRemote.quotient
      (CoreWheelEntry.occurrence rotation geometry d degree profile even)
      (originalVertex rotation geometry d degree profile even F v)) = v
  rw [← original_label rotation geometry d degree profile even F sphere v]
  exact Equiv.symm_apply_apply _ v

end
end FourColor.OriginalWheelLowOddSource
