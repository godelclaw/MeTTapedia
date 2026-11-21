import MettapediaFourColor.NativeBoundedNormalization
import MettapediaFourColor.NativeParallelCoreContinuation
import MettapediaFourColor.NativeTriangleContinuation

/-!
# Actual seam caps retain an independently specified odd budget

Both constructions retain complete shared boundary colourings. Parallel
caps use their disjoint odd interiors. Triangle caps choose whether to
retain or delete their three-valent seam hub, according to actual parity.
The one seam slot is paid by an odd vertex on the complementary cap.
-/
namespace FourColor.NativeSixOdd
open SimpleGraph Equiv Equiv.Perm Hypermap Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere NativeParallelCutSides NativeParallelCapGeometry
open NativeParallelCapTriangles ReferenceRotationRealization

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E)

/-- A strict recursive call retains its independently stated odd bound. -/
def Smaller (limit : ℕ := 6) : Prop := ∀ {W F : Type} [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] (S : RotationSystem.{0, 0, 0} W F) (core : W),
    Geometry S → (∀ v, 3 ≤ degree S v) →
    (∀ v, v ≠ core → degree S v ≤ 6) →
    (∀ v, v ≠ core → ¬ (rotationPrimalGraph S).Adj core v → 5 ≤ degree S v) →
    (NativeCoreParity.oddOutside S core).card ≤ limit →
    (∃ v, (rotationPrimalGraph S).Adj core v ∧ degree S v ≤ 4) →
    Nat.card S.D < Nat.card R.D → (rotationPrimalGraph S).Colorable 4

variable {limit : ℕ} (a b : R.D)
  (source : R.vertOf a = R.vertOf b)
  (target : R.vertOf (R.alpha a) = R.vertOf (R.alpha b))
  (geometry : Geometry R) (side : OrbitFace R → Prop)
  (separates : NativeFaceSideRotation.Cut R side (cut R a b))
  (different : R.edgeOf a ≠ R.edgeOf b)

include source target geometry separates different in
theorem parallel_raw_colour
    (upper : ∀ v, v ≠ R.vertOf a → degree R v ≤ 6)
    (remote : ∀ v, v ≠ R.vertOf a →
      ¬ (rotationPrimalGraph R).Adj (R.vertOf a) v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R (R.vertOf a)).card ≤ limit)
    (smaller : Smaller R limit) (ceiling : limit ≤ 12) :
    (rotationPrimalGraph (NativeParallelCapGeometry.raw R a b side separates)).Colorable 4 := by
  obtain ⟨F⟩ := NativeParallelCapGeometry.form R a b source target geometry side separates different
  let : Finite F.Dart := F.finite
  let : Fintype F.Dart := Fintype.ofFinite _
  let : DecidableEq F.Dart := F.decEq
  let raw := NativeParallelCapGeometry.raw R a b side separates
  obtain ⟨point, _⟩ := F.onto (raw.vertOf (NativeParallelCapGeometry.outer R a b side separates))
  let reverse : OrbitFace R → Prop := fun f => ¬ side f
  have reverseCut := NativeParallelCapFrame.complement_cut R a b side separates
  obtain ⟨N⟩ := NativeParallelCapGeometry.form R a b source target geometry reverse reverseCut
    different
  let : Finite N.Dart := N.finite
  let : Fintype N.Dart := Fintype.ofFinite _
  let : DecidableEq N.Dart := N.decEq
  let other := NativeParallelCapGeometry.raw R a b reverse reverseCut
  obtain ⟨otherPoint, _⟩ := N.onto
    (other.vertOf (NativeParallelCapGeometry.outer R a b reverse reverseCut))
  let S := NativeTriangularRealization.rotation F.toForm point
  let core := NativeParallelCapTriangles.core R a b geometry side separates F
  have sphere := NativeTriangularRealization.geometry F.toForm point
  have frame := NativeParallelJointOdd.frame R a b source target geometry side separates different
    F point N otherPoint upper remote (odd.trans ceiling)
  have bounded : (NativeCoreParity.oddOutside S core).card ≤ limit :=
    ((NativeParallelJointOdd.paired_budgets R a b source target geometry side separates
      different F point N otherPoint).1).trans odd
  have strict : Nat.card S.D < Nat.card R.D := by
    have size : Nat.card S.D ≤ Nat.card raw.D := F.size_le
    exact size.trans_lt
      (NativeParallelCapGeometry.strict_darts R a b source target geometry side separates)
  have colour : (rotationPrimalGraph S).Colorable 4 := by
    rcases NativeBoundedNormalization.normalize S core sphere frame.1 frame.2.1 limit ceiling
        bounded frame.2.2.2 with solved | pending
    · exact solved
    obtain ⟨B, bound⟩ := pending
    have size : Nat.card B.map.D ≤ Nat.card S.D := by
      simpa only [Nat.card_eq_fintype_card] using NativeTwoNormalization.size_le S B
    have child := smaller B.map B.core B.geometry B.minimum B.upper B.remote bound B.low
      (size.trans_lt strict)
    obtain ⟨whole, _⟩ := B.reconstruct child.some
    exact ⟨whole⟩
  obtain ⟨whole, _⟩ := NativeRotationFacialNormalization.reconstruct raw F
    (NativeParallelCapGeometry.cyclic R a b geometry side separates) point colour.some
  exact ⟨whole⟩

def parallel_shore_colour
    (upper : ∀ v, v ≠ R.vertOf a → degree R v ≤ 6)
    (remote : ∀ v, v ≠ R.vertOf a →
      ¬ (rotationPrimalGraph R).Adj (R.vertOf a) v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R (R.vertOf a)).card ≤ limit)
    (smaller : Smaller R limit) (ceiling : limit ≤ 12) :
    CliqueSeparatorColouring.ColouringOn (rotationPrimalGraph R)
      (NativeFaceShores.left R (boundary R a) side) (Fin 4) := by
  let iso := NativeParallelCapGeometry.graphIso R a b source target geometry side separates
  let colour := (parallel_raw_colour R a b source target geometry side separates
    different upper remote odd smaller ceiling).some
  exact SimpleGraph.Coloring.mk (fun v => colour (iso.symm v))
    (fun edge => colour.valid (iso.symm.map_rel_iff.mpr edge))

include source target geometry separates different in
theorem parallel_supplied
    (upper : ∀ v, v ≠ R.vertOf a → degree R v ≤ 6)
    (remote : ∀ v, v ≠ R.vertOf a →
      ¬ (rotationPrimalGraph R).Adj (R.vertOf a) v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R (R.vertOf a)).card ≤ limit)
    (smaller : Smaller R limit) (ceiling : limit ≤ 12) : (rotationPrimalGraph R).Colorable 4 := by
  let opposite : OrbitFace R → Prop := fun f => ¬ side f
  have reverse := NativeParallelCapFrame.complement_cut R a b side separates
  let left := parallel_shore_colour R a b source target geometry side separates different
    upper remote odd smaller ceiling
  let right := parallel_shore_colour R a b source target geometry opposite reverse different
    upper remote odd smaller ceiling
  have rightEq : NativeFaceShores.left R (boundary R a) opposite =
      NativeFaceShores.right R (boundary R a) side := by
    ext v
    simp only [NativeFaceShores.left, NativeFaceShores.right, opposite]
  have right' : CliqueSeparatorColouring.ColouringOn (rotationPrimalGraph R)
      (NativeFaceShores.right R (boundary R a) side) (Fin 4) := rightEq ▸ right
  obtain ⟨_, whole, _, _⟩ := CliqueSeparatorColouring.reconstruct (rotationPrimalGraph R)
    (shore_split R a b source target geometry side separates) left right'
  exact ⟨SimpleGraph.Coloring.mk (fun v => whole ⟨v, Finset.mem_univ _⟩)
    (fun edge => whole.valid edge)⟩

end
end FourColor.NativeSixOdd

namespace FourColor.NativeSixOdd
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere EulerianFourStar NativeThreeStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (d : R.D) (geometry : Geometry R)
  (three : degree R (R.vertOf d) = 3) (i : Fin 3) (notZero : i ≠ 0)
  {limit : ℕ}

local notation "c" => NativeThreeStar.neighbour R d 0
local notation "b" => NativeThreeStar.neighbour R d i
local notation "S" => NativeThreeStar.reduced R d geometry three
local notation "C" => NativeThreeStar.project R d geometry three c

include geometry three notZero in
theorem triangle_adaptive
    (upper : ∀ v, v ≠ c → degree R v ≤ 6)
    (remote : ∀ v, v ≠ c → ¬ (rotationPrimalGraph R).Adj c v → 5 ≤ degree R v)
    (budget : (NativeTriangleAdaptiveBudget.interiorOdd R d i).card + 1 ≤ limit)
    (ceiling : limit ≤ 12) :
    (rotationPrimalGraph R).Colorable 4 ∨
      ∃ F : NativeTwoNormalization.Form R,
        (NativeCoreParity.oddOutside F.map F.core).card ≤ limit := by
  by_cases odd : Odd (degree R b)
  · have higher := NativeCoreThreeStar.upper R d geometry three upper
    have lower := NativeCoreThreeStar.remote_minimum R d geometry three remote
    have paid := (NativeTriangleAdaptiveBudget.delete_bound R d geometry three i notZero odd).trans
      budget
    have low := NativePaidThreeReduction.supplied_low R d geometry three upper ⟨i,notZero,odd⟩
    rcases NativeBoundedNormalization.normalize S C (sphere_reduced R d geometry three)
        higher lower limit ceiling paid low with solved | pending
    · obtain ⟨full, _⟩ := NativeThreeStar.reconstruct R d geometry three solved.some
      exact Or.inl ⟨full⟩
    · obtain ⟨F, bound⟩ := pending
      exact Or.inr ⟨NativeHighCoreContinuation.prepend_three R d geometry three F, bound⟩
  · have count : (NativeCoreParity.oddOutside R c).card ≤ limit := by
      rw [NativeTriangleAdaptiveBudget.retain_bound R d geometry three i notZero odd]
      exact budget
    have low : ∃ v, (rotationPrimalGraph R).Adj c v ∧ degree R v ≤ 4 :=
      ⟨R.vertOf d, ⟨R.alpha d, rfl, by rw [R.alpha_involutive]⟩, by rw [three]; decide⟩
    exact NativeBoundedNormalization.normalize R c geometry upper remote limit ceiling count low

end
end FourColor.NativeSixOdd

namespace FourColor.NativeSixOdd
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere EulerianFourStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (d : R.D) (geometry : Geometry R)
  (four : degree R (R.vertOf d) = 4) (chord : R.D)
  (chordSource : R.vertOf chord = neighbour R d 0)
  (chordTarget : R.vertOf (R.alpha chord) = neighbour R d 2)
  (side : OrbitFace R → Prop) (separates : NativeBlockedTriangleSplit.Cut R d chord side)
  {limit : ℕ}

local notation "S" => NativeTriangleSideGeometry.raw R d chord side separates
local notation "outer" => NativeTriangleSideGeometry.outer R d chord side separates
local notation "other" => NativeTriangleJointBudget.opposite R side
local notation "reverse" => NativeTriangleJointBudget.reverse R d chord side separates
local notation "T" => NativeTriangleSideGeometry.raw R d chord other reverse
local notation "otherOuter" => NativeTriangleSideGeometry.outer R d chord other reverse

include geometry four chordSource chordTarget in
theorem triangle_raw_colour
    (upper : ∀ v, v ≠ neighbour R d 0 → degree R v ≤ 6)
    (remote : ∀ v, v ≠ neighbour R d 0 →
      ¬ (rotationPrimalGraph R).Adj (neighbour R d 0) v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R (neighbour R d 0)).card ≤ limit)
    (smaller : Smaller R limit) (ceiling : limit ≤ 12) : (rotationPrimalGraph (S)).Colorable 4 := by
  obtain ⟨i, nonzero, label⟩ := NativeTriangleCapFrame.orientation R d geometry four chord
    chordSource chordTarget side separates
  obtain ⟨j, otherNonzero, otherLabel⟩ := NativeTriangleCapFrame.orientation R d geometry four chord
    chordSource chordTarget other reverse
  have joint : (NativeTriangleAdaptiveBudget.interiorOdd (S) outer i).card +
      (NativeTriangleAdaptiveBudget.interiorOdd (T) otherOuter j).card ≤ limit := by
    rw [NativeTriangleJointBudget.interior_eq R d chord side separates i label,
      NativeTriangleJointBudget.interior_eq R d chord other reverse j otherLabel]
    exact (NativeTriangleJointBudget.joint R d geometry chord chordSource chordTarget
      side separates).trans odd
  have sphere := NativeTriangleSideGeometry.spherical R d geometry four chord chordSource
    chordTarget side separates
  have hubThree := NativeTriangleHubDegree.hub_three R d geometry four chord chordSource
    chordTarget side separates
  have positive := NativeTriangleAdaptiveBudget.interior_positive (T) otherOuter
    (NativeTriangleSideGeometry.spherical R d geometry four chord chordSource chordTarget
      other reverse)
    (NativeTriangleHubDegree.hub_three R d geometry four chord chordSource chordTarget
      other reverse) j otherNonzero
  have budget : (NativeTriangleAdaptiveBudget.interiorOdd (S) outer i).card + 1 ≤ limit := by omega
  rcases triangle_adaptive (S) outer sphere hubThree i nonzero
      (NativeTriangleCapFrame.upper R d chord side separates upper)
      (NativeTriangleCapFrame.remote_minimum R d geometry chord chordSource chordTarget
        side separates remote) budget ceiling with solved | pending
  · exact solved
  · obtain ⟨F, bound⟩ := pending
    have size : Nat.card F.map.D ≤ Nat.card (S).D := by
      simpa only [Nat.card_eq_fintype_card] using NativeTwoNormalization.size_le (S) F
    have strict := size.trans_lt (NativeTriangleSideGeometry.strict_darts R d geometry four
      chord chordSource chordTarget side separates)
    have colour := smaller F.map F.core F.geometry F.minimum F.upper F.remote bound F.low strict
    obtain ⟨full, _⟩ := F.reconstruct colour.some
    exact ⟨full⟩

omit side separates in
include geometry four chordSource chordTarget in
theorem triangle_supplied
    (upper : ∀ v, v ≠ neighbour R d 0 → degree R v ≤ 6)
    (remote : ∀ v, v ≠ neighbour R d 0 →
      ¬ (rotationPrimalGraph R).Adj (neighbour R d 0) v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R (neighbour R d 0)).card ≤ limit)
    (smaller : Smaller R limit) (ceiling : limit ≤ 12) : (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨side, separates, _⟩ := NativeBlockedTriangleSplit.supplied R d geometry four chord
    chordSource chordTarget
  let oppositeSide := NativeTriangleJointBudget.opposite R side
  have oppositeCut := NativeTriangleJointBudget.reverse R d chord side separates
  have left := triangle_raw_colour R d geometry four chord chordSource chordTarget
    side separates upper remote odd smaller ceiling
  have right := triangle_raw_colour R d geometry four chord chordSource chordTarget
    oppositeSide oppositeCut upper remote odd smaller ceiling
  obtain ⟨_, full, _, _⟩ := NativeTriangleContinuation.reconstruct R d geometry four chord
    chordSource chordTarget side separates left.some right.some
  exact ⟨full⟩

end
end FourColor.NativeSixOdd
