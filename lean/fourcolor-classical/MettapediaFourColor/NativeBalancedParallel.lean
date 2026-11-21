import MettapediaFourColor.NativeSixOddColouring

/-!
# Balanced actual parallel contacts close independently

The quantitative condition counts odd source vertices on each shore and
its actual triangular incidences at the seam tip. Each cap then lies in
the closed six-odd domain. Their complete colourings align on the shared
edge. There is no recursive colouring hypothesis in this consumer.
-/
namespace FourColor.NativeBalancedParallel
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

/-- Odd nonseam vertices on one literal source shore. -/
def sourceOdd (a : R.D) (side : OrbitFace R → Prop) : Finset V :=
  ((NativeCoreParity.oddOutside R (R.vertOf a)).erase (R.vertOf (R.alpha a))).filter
    (fun v => v ∈ NativeFaceShores.left R (boundary R a) side)

variable (a b : R.D)
  (source : R.vertOf a = R.vertOf b)
  (target : R.vertOf (R.alpha a) = R.vertOf (R.alpha b))
  (geometry : Geometry R) (side : OrbitFace R → Prop)
  (separates : NativeFaceSideRotation.Cut R side (cut R a b))
  (different : R.edgeOf a ≠ R.edgeOf b)

section Cap
variable (F : NativeParallelCapGeometry.Form R a b side separates)
local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq

include source target different in
theorem cap_odd_bound (outer : F.Dart) :
    let S := NativeTriangularRealization.rotation F.toForm outer
    let c := core R a b geometry side separates F
    (NativeCoreParity.oddOutside S c).card ≤ (sourceOdd R a side).card +
      (if Odd (triangles R side (R.vertOf (R.alpha a))).card then 1 else 0) := by
  let S := NativeTriangularRealization.rotation F.toForm outer
  let c := core R a b geometry side separates F
  let h := tip R a b geometry side separates F
  let L := labels R a b geometry side separates F
  let I := ParallelCapOddBudget.interior S c h
  have subset : (I.image L) ⊆ sourceOdd R a side := by
    intro v member
    have original := NativeParallelJointOdd.image_subset R a b source target geometry
      side separates different F outer member
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp member
    have shore := NativeFaceSideShore.member R (boundary R a) side
      (rawLabels R a b geometry side separates F w)
    exact Finset.mem_filter.mpr ⟨original, shore⟩
  have count := Finset.card_le_card subset
  rw [Finset.card_image_of_injective _ (labels_injective R a b geometry side separates F)]
    at count
  have degreeTip : degree S h = (triangles R side (R.vertOf (R.alpha a))).card := by
    rw [degree_count R a b geometry side separates different F outer h, label_tip]
  change (NativeCoreParity.oddOutside S c).card ≤ _
  rw [ParallelCapOddBudget.count S c h
    (NativeParallelCapFrame.seam_edge R a b source target geometry side separates F outer),
    degreeTip]
  exact Nat.add_le_add_right count _

end Cap

include source target geometry separates different in
theorem raw_colour
    (upper : ∀ v, v ≠ R.vertOf a → degree R v ≤ 6)
    (remote : ∀ v, v ≠ R.vertOf a →
      ¬ (rotationPrimalGraph R).Adj (R.vertOf a) v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R (R.vertOf a)).card ≤ 12)
    (balanced : (sourceOdd R a side).card +
      (if Odd (triangles R side (R.vertOf (R.alpha a))).card then 1 else 0) ≤ 6) :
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
    F point N otherPoint upper remote odd
  have bounded : (NativeCoreParity.oddOutside S core).card ≤ 6 :=
    (cap_odd_bound R a b source target geometry side separates different F point).trans balanced
  have colour := NativeSixOdd.colourable S core sphere frame.1 frame.2.1 bounded
  obtain ⟨whole, _⟩ := NativeRotationFacialNormalization.reconstruct raw F
    (NativeParallelCapGeometry.cyclic R a b geometry side separates) point colour.some
  exact ⟨whole⟩

def shore_colour
    (upper : ∀ v, v ≠ R.vertOf a → degree R v ≤ 6)
    (remote : ∀ v, v ≠ R.vertOf a →
      ¬ (rotationPrimalGraph R).Adj (R.vertOf a) v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R (R.vertOf a)).card ≤ 12)
    (balanced : (sourceOdd R a side).card +
      (if Odd (triangles R side (R.vertOf (R.alpha a))).card then 1 else 0) ≤ 6) :
    CliqueSeparatorColouring.ColouringOn (rotationPrimalGraph R)
      (NativeFaceShores.left R (boundary R a) side) (Fin 4) := by
  let iso := NativeParallelCapGeometry.graphIso R a b source target geometry side separates
  let colour := (raw_colour R a b source target geometry side separates
    different upper remote odd balanced).some
  exact SimpleGraph.Coloring.mk (fun v => colour (iso.symm v))
    (fun edge => colour.valid (iso.symm.map_rel_iff.mpr edge))

include source target geometry separates different in
theorem supplied
    (upper : ∀ v, v ≠ R.vertOf a → degree R v ≤ 6)
    (remote : ∀ v, v ≠ R.vertOf a →
      ¬ (rotationPrimalGraph R).Adj (R.vertOf a) v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R (R.vertOf a)).card ≤ 12)
    (balanced : (sourceOdd R a side).card +
      (if Odd (triangles R side (R.vertOf (R.alpha a))).card then 1 else 0) ≤ 6)
    (otherBalanced : (sourceOdd R a (fun f => ¬ side f)).card +
      (if Odd (triangles R (fun f => ¬ side f) (R.vertOf (R.alpha a))).card
        then 1 else 0) ≤ 6) : (rotationPrimalGraph R).Colorable 4 := by
  let opposite : OrbitFace R → Prop := fun f => ¬ side f
  have reverse := NativeParallelCapFrame.complement_cut R a b side separates
  let left := shore_colour R a b source target geometry side separates different
    upper remote odd balanced
  let right := shore_colour R a b source target geometry opposite reverse different
    upper remote odd otherBalanced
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
end FourColor.NativeBalancedParallel
