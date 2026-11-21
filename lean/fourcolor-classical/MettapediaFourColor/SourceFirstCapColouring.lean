import MettapediaFourColor.SourceRetainedWheelColouring
import MettapediaFourColor.SourceExceptionalOddCount
import MettapediaFourColor.SourceLowOddCapConsumer

/-!
# A saturated first parallel cap colours its original retained-wheel source

Exact original parity before the cap leaves at most one exceptional odd
vertex afterwards: its actual seam tip. The cap supplies the whole original
source image, connected fibres and retained wheel. At saturation its core
therefore contains at most one original pentagon, whereas the geometric
interior count requires at least two. The original source is coloured
without a recursive colouring input.
-/
namespace FourColor.SourceFirstCapColouring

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
  (originalDegrees : ∀ x, G.degree x = 5 ∨ G.degree x = 6)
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
local notation "h" => NativeParallelCapTriangles.tip R a b geometry side separates F
local notation "L" => labels R a b geometry side separates F
local notation "Q" => NativeParallelCapQuotient.collapse R a b geometry side separates F

variable (q : X → V) (onto : Function.Surjective q)
  (observed : G.map q = rotationPrimalGraph R)
  (single : SourceConnectedFibres.SingleCore q (R.vertOf a))
  (fibres : SourceConnectedFibres.Connected G q)
  (A : OriginalOddAncestry.Data G R (R.vertOf a))
  (readback : ∀ v, v ≠ R.vertOf a → q (A.vertex v) = v)
  (upper : ∀ v, v ≠ R.vertOf a → degree R v ≤ 6)
  (remote : ∀ v, v ≠ R.vertOf a →
    ¬ (rotationPrimalGraph R).Adj (R.vertOf a) v → 5 ≤ degree R v)
  (odd : (NativeCoreParity.oddOutside R (R.vertOf a)).card ≤ 12)
  (large : 7 ≤ Nat.card {x // q x = R.vertOf a})

omit [DecidableEq X] in
include source target geometry separates different in
theorem odd_except_tip (v : Orbit F.map.node) (away : v ≠ c) (oddV : Odd (degree S v)) :
    G.degree (A.vertex (L v)) = 5 ∨ v = h := by
  by_cases atTip : v = h
  · exact Or.inr atTip
  have oldAway : L v ≠ R.vertOf a := by
    intro same
    exact away (labels_injective R a b geometry side separates F
      (same.trans (label_core R a b geometry side separates F).symm))
  have off : L v ∉ boundary R a := by
    simp only [boundary,Finset.mem_insert,Finset.mem_singleton,not_or]
    refine ⟨oldAway,?_⟩
    intro same
    exact atTip (labels_injective R a b geometry side separates F
      (same.trans (label_tip R a b geometry side separates F).symm))
  have same := NativeParallelCapFrame.unchanged R a b source target geometry side separates
    different F outer v off
  exact Or.inl ((A.parity (L v) oldAway).mp (same ▸ oddV))

omit [DecidableEq X] in
include source target geometry separates different in
theorem exceptional_bound :
    (OriginalOddDefectBudget.exceptional G
      (NativeTriangularRealization.rotation F.toForm outer)
      (NativeParallelCapTriangles.core R a b geometry side separates F)
      ((OriginalLowOddAncestry.of_exact G R (R.vertOf a) A).capStep a b source target
        geometry side separates different F outer upper)).card ≤ 1 := by
  have subset : OriginalOddDefectBudget.exceptional G S c
      ((OriginalLowOddAncestry.of_exact G R (R.vertOf a) A).capStep a b source target
        geometry side separates different F outer upper) ⊆ {h} := by
    intro v member
    obtain ⟨away,oddV,notFive⟩ := (Finset.mem_filter.mp member).2
    rcases odd_except_tip R a b source target geometry side separates different F outer A
        v away oddV with five | atTip
    · exact (notFive five).elim
    · exact Finset.mem_singleton.mpr atTip
  exact (Finset.card_le_card subset).trans (by simp)

include sphere originalDegrees source target geometry separates different onto observed single
  fibres readback upper remote odd large in
theorem colourable (remaining : NativeSimpleSaturatedFrontier.Residual
    (NativeTriangularRealization.rotation F.toForm outer)
    (NativeParallelCapTriangles.core R a b geometry side separates F))
    (domain : WheelGeometricDomain.Data rotation) (d : G.Dart) (six : G.degree d.fst = 6)
    (profile : ∀ i : EvenWheelBoundaryReading.Index 1,
      G.degree (EvenWheelBoundaryReading.petal rotation d i) = 6)
    (marked : ∀ x ∈ (CoreWheelEntry.occurrence rotation domain d six profile
      (by decide : Even 6)).cluster, q x = R.vertOf a) : G.Colorable 4 := by
  have coreImage : Q (R.vertOf a) = c :=
    (NativeParallelCapQuotient.core_fibre R a b geometry side separates F _).mpr (Or.inl rfl)
  have ontoNew : Function.Surjective (Q ∘ q) :=
    (NativeParallelCapQuotient.onto R a b geometry side separates F).comp onto
  have graphNew : G.map (Q ∘ q) = rotationPrimalGraph S :=
    NativeParallelCapQuotient.source_graph R a b source target geometry side separates
      F outer G q observed
  have singleNew : SourceConnectedFibres.SingleCore (Q ∘ q) c :=
    SourceConnectedFibres.single_comp q (R.vertOf a) single Q c
      (NativeParallelConnectedFibres.single_core R a b geometry side separates F) coreImage
  have fibresNew : SourceConnectedFibres.Connected G (Q ∘ q) :=
    NativeParallelConnectedFibres.from_source R a b source target geometry side separates
      different F G q observed fibres
  have largeNew : 7 ≤ Nat.card {x // (Q ∘ q) x = c} := by
    let embed : {x // q x = R.vertOf a} → {x // (Q ∘ q) x = c} :=
      fun x => ⟨x.val,(congrArg Q x.property).trans coreImage⟩
    have injective : Function.Injective embed := by
      intro x y same
      exact Subtype.ext (congrArg (fun x : {x // (Q ∘ q) x = c} => x.val) same)
    exact large.trans (Nat.card_le_card_of_injective embed injective)
  let low := OriginalLowOddAncestry.of_exact G R (R.vertOf a) A
  let next := low.capStep a b source target geometry side separates different F outer upper
  have readbackNew : ∀ v, v ≠ c → (Q ∘ q) (next.vertex v) = v :=
    OriginalLowOddTransport.cap R a b source target geometry side separates different
      F outer low upper q readback
  have frame := NativeParallelCapResource.frame R a b source target geometry side separates
    different F outer upper remote odd
  have few := exceptional_bound R a b source target geometry side separates different F outer
    A upper
  apply SourceRetainedWheelColouring.colourable_of_one_odd_defect rotation sphere originalDegrees
    S c (NativeTriangularRealization.geometry F.toForm outer) remaining (Q ∘ q) next readbackNew
    ontoNew graphNew singleNew fibresNew largeNew frame.2.1 frame.2.2.1 domain d six profile
    _ few
  intro x member
  exact (congrArg Q (marked x member)).trans coreImage

end
end FourColor.SourceFirstCapColouring
