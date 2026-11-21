import MettapediaFourColor.ParallelCapOddBudget
import MettapediaFourColor.NativeParallelFiveSixContinuation

/-!
# Parallel edges at an arbitrary marked core supply strict continuations

The other seam vertex has degree at most six. Exact joint odd accounting
admits both normalized caps even when the marked core has larger degree.
Complete cap colourings align on the actual two-vertex clique. The strict
smaller-map hypothesis remains explicit; universal induction is separate.
-/
namespace FourColor.NativeParallelCoreContinuation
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
  (R : RotationSystem.{0, 0, 0} V E) (a b : R.D)
  (source : R.vertOf a = R.vertOf b)
  (target : R.vertOf (R.alpha a) = R.vertOf (R.alpha b))
  (geometry : Geometry R) (side : OrbitFace R → Prop)
  (separates : NativeFaceSideRotation.Cut R side (cut R a b))
  (different : R.edgeOf a ≠ R.edgeOf b)

include source target geometry separates different in
theorem raw_colour
    (upper : ∀ v, v ≠ R.vertOf a → degree R v ≤ 6)
    (remote : ∀ v, v ≠ R.vertOf a →
      ¬ (rotationPrimalGraph R).Adj (R.vertOf a) v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R (R.vertOf a)).card ≤ 12)
    (smaller : NativeTwoSeamContinuation.Smaller R) :
    (rotationPrimalGraph (NativeParallelCapGeometry.raw R a b side separates)).Colorable 4 := by
  obtain ⟨F⟩ := NativeParallelCapGeometry.form R a b source target geometry side separates different
  let : Finite F.Dart := F.finite
  let : Fintype F.Dart := Fintype.ofFinite _
  let : DecidableEq F.Dart := F.decEq
  let raw := NativeParallelCapGeometry.raw R a b side separates
  obtain ⟨point, _⟩ := F.onto (raw.vertOf (NativeParallelCapGeometry.outer R a b side separates))
  let reverse : OrbitFace R → Prop := fun f => ¬ side f
  have reverseCut := NativeParallelCapFrame.complement_cut R a b side separates
  obtain ⟨N⟩ := NativeParallelCapGeometry.form R a b source target geometry reverse reverseCut different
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
    F point N otherPoint upper remote odd
  have strict : Nat.card S.D < Nat.card R.D := by
    have size : Nat.card S.D ≤ Nat.card raw.D := F.size_le
    exact size.trans_lt
      (NativeParallelCapGeometry.strict_darts R a b source target geometry side separates)
  have colour : (rotationPrimalGraph S).Colorable 4 := by
    rcases NativeTwoNormalization.normalize S core sphere frame.1 frame.2.1 frame.2.2.1
        frame.2.2.2 with solved | pending
    · exact solved
    obtain ⟨B⟩ := pending
    have size : Nat.card B.map.D ≤ Nat.card S.D := by
      simpa only [Nat.card_eq_fintype_card] using NativeTwoNormalization.size_le S B
    have child := smaller B.map B.core B.geometry B.minimum B.upper B.remote B.odd B.low
      (size.trans_lt strict)
    obtain ⟨whole, _⟩ := B.reconstruct child.some
    exact ⟨whole⟩
  obtain ⟨whole, _⟩ := NativeRotationFacialNormalization.reconstruct raw F
    (NativeParallelCapGeometry.cyclic R a b geometry side separates) point colour.some
  exact ⟨whole⟩

def shore_colour
    (upper : ∀ v, v ≠ R.vertOf a → degree R v ≤ 6)
    (remote : ∀ v, v ≠ R.vertOf a →
      ¬ (rotationPrimalGraph R).Adj (R.vertOf a) v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R (R.vertOf a)).card ≤ 12)
    (smaller : NativeTwoSeamContinuation.Smaller R) :
    CliqueSeparatorColouring.ColouringOn (rotationPrimalGraph R)
      (NativeFaceShores.left R (boundary R a) side) (Fin 4) := by
  let iso := NativeParallelCapGeometry.graphIso R a b source target geometry side separates
  let colour := (raw_colour R a b source target geometry side separates
    different upper remote odd smaller).some
  exact SimpleGraph.Coloring.mk (fun v => colour (iso.symm v))
    (fun edge => colour.valid (iso.symm.map_rel_iff.mpr edge))

include source target geometry separates different in
theorem supplied
    (upper : ∀ v, v ≠ R.vertOf a → degree R v ≤ 6)
    (remote : ∀ v, v ≠ R.vertOf a →
      ¬ (rotationPrimalGraph R).Adj (R.vertOf a) v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R (R.vertOf a)).card ≤ 12)
    (smaller : NativeTwoSeamContinuation.Smaller R) : (rotationPrimalGraph R).Colorable 4 := by
  let opposite : OrbitFace R → Prop := fun f => ¬ side f
  have reverse := NativeParallelCapFrame.complement_cut R a b side separates
  let left := shore_colour R a b source target geometry side separates different
    upper remote odd smaller
  let right := shore_colour R a b source target geometry opposite reverse different
    upper remote odd smaller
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

omit a b source target side separates different in
include geometry in
theorem simple_or_colourable (core : V)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (away : NativeSimpleCore.Away R core)
    (smaller : NativeTwoSeamContinuation.Smaller R) :
    NativeSimpleCore.Simple R ∨ (rotationPrimalGraph R).Colorable 4 := by
  by_cases simple : NativeSimpleCore.Simple R
  · exact Or.inl simple
  change ¬ ∀ a b : R.D, R.vertOf a = R.vertOf b →
    R.vertOf (R.alpha a) = R.vertOf (R.alpha b) → a = b at simple
  push Not at simple
  obtain ⟨a, b, source, target, different⟩ := simple
  have atCore : R.vertOf a = core ∨ R.vertOf (R.alpha a) = core := by
    by_cases first : R.vertOf a = core
    · exact Or.inl first
    · apply Or.inr
      by_contra second
      exact different (away a b first second source target)
  obtain ⟨a, b, atCore, source, target, different⟩ : ∃ a b : R.D,
      R.vertOf a = core ∧ R.vertOf a = R.vertOf b ∧
        R.vertOf (R.alpha a) = R.vertOf (R.alpha b) ∧ a ≠ b := by
    rcases atCore with first | second
    · exact ⟨a, b, first, source, target, different⟩
    · exact ⟨R.alpha a, R.alpha b, second, target,
        by simpa only [R.alpha_involutive] using source,
        fun same => different (R.alpha.injective same)⟩
  have edges : R.edgeOf a ≠ R.edgeOf b := by
    intro same
    rcases R.edge_fiber_two_cases rfl same with equal | reverse
    · exact different equal
    · rw [reverse] at source
      exact R.no_self_loops b source.symm
  obtain ⟨side, separates⟩ := NativeParallelFaceCut.exists_cut R geometry a b source target edges
  apply Or.inr
  apply supplied R a b source target geometry side separates edges
  · simpa only [atCore] using upper
  · simpa only [atCore] using remote
  · simpa only [atCore] using odd
  · exact smaller

end
end FourColor.NativeParallelCoreContinuation
