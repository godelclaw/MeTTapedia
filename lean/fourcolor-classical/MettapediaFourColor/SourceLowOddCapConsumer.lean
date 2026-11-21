import MettapediaFourColor.SourceLowOddColouring
import MettapediaFourColor.OriginalLowOddTransport

/-!
# An actual parallel cap with one saturated ear colours its original source

The cap supplies its exact source quotient, connected fibres and low-odd
ancestry from the input operation. No ancestry or successful colouring of
the new map is assumed. If its actual simple spherical output has one ear
and a degree-eight core at twelve-odd saturation, the original region
theorem supplies a complete original source colouring directly.
-/
namespace FourColor.SourceLowOddCapConsumer
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness EulerianSphere
open NativeParallelCutSides NativeParallelCapGeometry NativeParallelCapTriangles
open ReferenceRotationRealization

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {X V E : Type} [Fintype X] [DecidableEq X]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph X} [DecidableRel G.Adj]
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (originalDegrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
  (R : RotationSystem.{0, 0, 0} V E) (a b : R.D)
  (source : R.vertOf a = R.vertOf b)
  (target : R.vertOf (R.alpha a) = R.vertOf (R.alpha b))
  (geometry : Geometry R) (side : OrbitFace R → Prop)
  (separates : NativeFaceSideRotation.Cut R side (cut R a b))
  (different : R.edgeOf a ≠ R.edgeOf b)
  (F : NativeParallelCapGeometry.Form R a b side separates)
local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq
variable (outer : F.Dart)
local notation "S" => NativeTriangularRealization.rotation F.toForm outer
local notation "c" => NativeParallelCapTriangles.core R a b geometry side separates F
local notation "Q" => NativeParallelCapQuotient.collapse R a b geometry side separates F

variable (q : X → V) (onto : Function.Surjective q)
  (observed : G.map q = rotationPrimalGraph R)
  (single : SourceConnectedFibres.SingleCore q (R.vertOf a))
  (fibres : SourceConnectedFibres.Connected G q)
  (A : OriginalLowOddAncestry.Data G R (R.vertOf a))
  (readback : ∀ v, v ≠ R.vertOf a → q (A.vertex v) = v)
  (upper : ∀ v, v ≠ R.vertOf a → degree R v ≤ 6)
  (large : 7 ≤ Nat.card {v // q v = R.vertOf a})

include sphere originalDegrees source target geometry separates different onto observed
  single fibres readback upper large in
theorem colourable (simple : NativeSimpleCore.Simple S)
    (degrees : ∀ v, v ≠ c → degree S v = 3 ∨ degree S v = 5 ∨ degree S v = 6)
    (full : (NativeCoreParity.oddOutside S c).card = 12)
    (one : (NativeThreeFringeSupply.threes S c).card = 1)
    (eight : degree S c = 8) : G.Colorable 4 := by
  have marked : Q (R.vertOf a) = c :=
    (NativeParallelCapQuotient.core_fibre R a b geometry side separates F _).mpr (Or.inl rfl)
  have ontoNew : Function.Surjective (Q ∘ q) :=
    (NativeParallelCapQuotient.onto R a b geometry side separates F).comp onto
  have graphNew : G.map (Q ∘ q) = rotationPrimalGraph S :=
    NativeParallelCapQuotient.source_graph R a b source target geometry side separates
      F outer G q observed
  have singleNew : SourceConnectedFibres.SingleCore (Q ∘ q) c :=
    SourceConnectedFibres.single_comp q (R.vertOf a) single Q c
      (NativeParallelConnectedFibres.single_core R a b geometry side separates F) marked
  have fibresNew : SourceConnectedFibres.Connected G (Q ∘ q) :=
    NativeParallelConnectedFibres.from_source R a b source target geometry side separates
      different F G q observed fibres
  have largeNew : 7 ≤ Nat.card {v // (Q ∘ q) v = c} := by
    let embed : {v // q v = R.vertOf a} → {v // (Q ∘ q) v = c} :=
      fun v => ⟨v.val,(congrArg Q v.property).trans marked⟩
    have injective : Function.Injective embed := by
      intro x y same
      apply Subtype.ext
      exact congrArg (fun v : {v // (Q ∘ q) v = c} => v.val) same
    exact large.trans (Nat.card_le_card_of_injective embed injective)
  let next := A.capStep a b source target geometry side separates different F outer upper
  have readbackNew : ∀ v, v ≠ c → (Q ∘ q) (next.vertex v) = v :=
    OriginalLowOddTransport.cap R a b source target geometry side separates different
      F outer A upper q readback
  exact SourceLowOddColouring.supplied_single_ear rotation sphere originalDegrees S c
    (Q ∘ q) next readbackNew (NativeTriangularRealization.geometry F.toForm outer) simple
    ontoNew graphNew singleNew fibresNew largeNew degrees full one eight

end
end FourColor.SourceLowOddCapConsumer
