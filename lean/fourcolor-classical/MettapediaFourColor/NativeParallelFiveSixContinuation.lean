import MettapediaFourColor.NativeParallelCapFrame
import MettapediaFourColor.NativeTwoSeamContinuation
import MettapediaFourColor.NativeSimpleCore

/-!
# Both literal parallel caps close under strict native induction

In a five/six native sphere the two normalized seam vertices have degree
at most four. Each cap retains remote minimum five and Euler pays its odd
resource. Actual strict child colourings reconstruct through the same
labelled shore graphs and align on the two-vertex clique seam.
-/
namespace FourColor.NativeParallelFiveSixContinuation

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
theorem raw_colour (degrees : ∀ v, degree R v = 5 ∨ degree R v = 6)
    (smaller : NativeTwoSeamContinuation.Smaller R) :
    (rotationPrimalGraph (NativeParallelCapGeometry.raw R a b side separates)).Colorable 4 := by
  obtain ⟨F⟩ := NativeParallelCapGeometry.form R a b source target geometry side separates different
  let : Finite F.Dart := F.finite
  let : Fintype F.Dart := Fintype.ofFinite _
  let : DecidableEq F.Dart := F.decEq
  let raw := NativeParallelCapGeometry.raw R a b side separates
  obtain ⟨point,_⟩ := F.onto (raw.vertOf (NativeParallelCapGeometry.outer R a b side separates))
  let S := NativeTriangularRealization.rotation F.toForm point
  let core := NativeParallelCapTriangles.core R a b geometry side separates F
  have sphere := NativeTriangularRealization.geometry F.toForm point
  have frame := NativeParallelCapFrame.frame R a b source target geometry side separates
    different F point degrees
  have strict : Nat.card S.D < Nat.card R.D := by
    have le : Nat.card S.D ≤ Nat.card raw.D := F.size_le
    exact le.trans_lt (NativeParallelCapGeometry.strict_darts R a b source target geometry
      side separates)
  have colour : (rotationPrimalGraph S).Colorable 4 := by
    rcases NativeTwoNormalization.normalize S core sphere frame.1 frame.2.1 frame.2.2.1
        frame.2.2.2 with solved | pending
    · exact solved
    obtain ⟨B⟩ := pending
    have size : Nat.card B.map.D ≤ Nat.card S.D := by
      simpa only [Nat.card_eq_fintype_card] using NativeTwoNormalization.size_le S B
    have child := smaller B.map B.core B.geometry B.minimum B.upper B.remote B.odd B.low
      (size.trans_lt strict)
    obtain ⟨whole,_⟩ := B.reconstruct child.some
    exact ⟨whole⟩
  obtain ⟨whole,_⟩ := NativeRotationFacialNormalization.reconstruct raw F
    (NativeParallelCapGeometry.cyclic R a b geometry side separates) point colour.some
  exact ⟨whole⟩

def shore_colour (degrees : ∀ v, degree R v = 5 ∨ degree R v = 6)
    (smaller : NativeTwoSeamContinuation.Smaller R) :
    CliqueSeparatorColouring.ColouringOn (rotationPrimalGraph R)
      (NativeFaceShores.left R (boundary R a) side) (Fin 4) := by
  let iso := NativeParallelCapGeometry.graphIso R a b source target geometry side separates
  let colour := (raw_colour R a b source target geometry side separates
    different degrees smaller).some
  exact SimpleGraph.Coloring.mk (fun v => colour (iso.symm v))
    (fun edge => colour.valid (iso.symm.map_rel_iff.mpr edge))

include source target geometry separates different in
theorem supplied (degrees : ∀ v, degree R v = 5 ∨ degree R v = 6)
    (smaller : NativeTwoSeamContinuation.Smaller R) : (rotationPrimalGraph R).Colorable 4 := by
  let opposite : OrbitFace R → Prop := fun f => ¬ side f
  have reverse := NativeParallelCapFrame.complement_cut R a b side separates
  let left := shore_colour R a b source target geometry side separates different degrees smaller
  let right := shore_colour R a b source target geometry opposite reverse different degrees smaller
  have rightEq : NativeFaceShores.left R (boundary R a) opposite =
      NativeFaceShores.right R (boundary R a) side := by
    ext v
    simp only [NativeFaceShores.left,NativeFaceShores.right,opposite]
  have right' : CliqueSeparatorColouring.ColouringOn (rotationPrimalGraph R)
      (NativeFaceShores.right R (boundary R a) side) (Fin 4) := rightEq ▸ right
  obtain ⟨_,whole,_,_⟩ := CliqueSeparatorColouring.reconstruct (rotationPrimalGraph R)
    (shore_split R a b source target geometry side separates) left right'
  exact ⟨SimpleGraph.Coloring.mk (fun v => whole ⟨v,Finset.mem_univ _⟩)
    (fun edge => whole.valid edge)⟩

omit a b source target side separates different in
include geometry in
theorem simple_or_colourable (degrees : ∀ v, degree R v = 5 ∨ degree R v = 6)
    (smaller : NativeTwoSeamContinuation.Smaller R) :
    NativeSimpleCore.Simple R ∨ (rotationPrimalGraph R).Colorable 4 := by
  by_cases simple : NativeSimpleCore.Simple R
  · exact Or.inl simple
  change ¬ ∀ a b : R.D, R.vertOf a = R.vertOf b →
    R.vertOf (R.alpha a) = R.vertOf (R.alpha b) → a = b at simple
  push Not at simple
  obtain ⟨a,b,source,target,different⟩ := simple
  have edges : R.edgeOf a ≠ R.edgeOf b := by
    intro same
    rcases R.edge_fiber_two_cases rfl same with equal | reverse
    · exact different equal
    · rw [reverse] at source
      exact R.no_self_loops b source.symm
  obtain ⟨side,separates⟩ := NativeParallelFaceCut.exists_cut R geometry a b source target edges
  exact Or.inr (supplied R a b source target geometry side separates edges degrees smaller)

end
end FourColor.NativeParallelFiveSixContinuation
