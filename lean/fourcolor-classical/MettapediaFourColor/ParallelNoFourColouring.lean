import MettapediaFourColor.ParallelNoFourCurvature
import MettapediaFourColor.NativeEightOddColouring

/-!
# Three/five/six off-seam degrees close a nine-odd parallel input

Every vertex off the two seam endpoints has degree three, five or six.
The seam tip has degree at most six and may itself be four-valent.
Curvature strictly lowers each actual cap odd budget. With at most nine
odd input vertices, the closed eight-odd theorem colours both caps. Their
complete fields align on the actual two-vertex clique and reconstruct
the entire input.
-/
namespace FourColor.ParallelNoFourColouring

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
  (tipUpper : degree R (R.vertOf (R.alpha a)) ≤ 6)
  (profile : ∀ v, v ≠ R.vertOf a → v ≠ R.vertOf (R.alpha a) →
    degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
  (remote : ∀ v, v ≠ R.vertOf a →
    ¬ (rotationPrimalGraph R).Adj (R.vertOf a) v → 5 ≤ degree R v)
  (odd : (NativeCoreParity.oddOutside R (R.vertOf a)).card ≤ 9)

include source target geometry separates different tipUpper profile remote odd in
theorem raw_colour :
    (rotationPrimalGraph (NativeParallelCapGeometry.raw R a b side separates)).Colorable 4 := by
  obtain ⟨F⟩ := NativeParallelCapGeometry.form R a b source target geometry side separates different
  let : Finite F.Dart := F.finite
  let : Fintype F.Dart := Fintype.ofFinite _
  let : DecidableEq F.Dart := F.decEq
  let raw := NativeParallelCapGeometry.raw R a b side separates
  obtain ⟨point,_⟩ := F.onto (raw.vertOf (NativeParallelCapGeometry.outer R a b side separates))
  let reverse : OrbitFace R → Prop := fun f => ¬ side f
  have reverseCut := NativeParallelCapFrame.complement_cut R a b side separates
  obtain ⟨N⟩ := NativeParallelCapGeometry.form R a b source target geometry reverse reverseCut
    different
  let : Finite N.Dart := N.finite
  let : Fintype N.Dart := Fintype.ofFinite _
  let : DecidableEq N.Dart := N.decEq
  let otherRaw := NativeParallelCapGeometry.raw R a b reverse reverseCut
  obtain ⟨other,_⟩ := N.onto
    (otherRaw.vertOf (NativeParallelCapGeometry.outer R a b reverse reverseCut))
  let S := NativeTriangularRealization.rotation F.toForm point
  let c := core R a b geometry side separates F
  have drop := NativeParallelNoFourDrop.both_strict R a b source target geometry
    side separates different F point N other profile
  have upper : ∀ v, v ≠ R.vertOf a → degree R v ≤ 6 := by
    intro v away
    by_cases same : v = R.vertOf (R.alpha a)
    · rw [same]
      exact tipUpper
    · rcases profile v away same with a | b | c <;> omega
  have frame := NativeParallelJointOdd.frame R a b source target geometry side separates
    different F point N other upper remote (by omega)
  have bounded : (NativeCoreParity.oddOutside S c).card ≤ 8 := by
    have bound : (NativeCoreParity.oddOutside S c).card + 1 ≤ 9 := drop.1.trans odd
    omega
  have colour : (rotationPrimalGraph S).Colorable 4 :=
    NativeEightOdd.colourable S c (NativeTriangularRealization.geometry F.toForm point)
      frame.1 frame.2.1 bounded
  obtain ⟨whole,_⟩ := NativeRotationFacialNormalization.reconstruct raw F
    (NativeParallelCapGeometry.cyclic R a b geometry side separates) point colour.some
  exact ⟨whole⟩

def shore_colour : CliqueSeparatorColouring.ColouringOn (rotationPrimalGraph R)
    (NativeFaceShores.left R (boundary R a) side) (Fin 4) := by
  let iso := NativeParallelCapGeometry.graphIso R a b source target geometry side separates
  let colour := (raw_colour R a b source target geometry side separates different
    tipUpper profile remote odd).some
  exact SimpleGraph.Coloring.mk (fun v => colour (iso.symm v))
    (fun edge => colour.valid (iso.symm.map_rel_iff.mpr edge))

include source target geometry separates different tipUpper profile remote odd in
theorem colourable : (rotationPrimalGraph R).Colorable 4 := by
  let opposite : OrbitFace R → Prop := fun f => ¬ side f
  have reverse := NativeParallelCapFrame.complement_cut R a b side separates
  let left := shore_colour R a b source target geometry side separates different
    tipUpper profile remote odd
  let right := shore_colour R a b source target geometry opposite reverse different
    tipUpper profile remote odd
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

omit side separates in
include source target geometry different tipUpper profile remote odd in
theorem supplied : (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨side,separates⟩ := NativeParallelFaceCut.exists_cut R geometry a b source target different
  exact colourable R a b source target geometry side separates different tipUpper profile remote odd

end
end FourColor.ParallelNoFourColouring
