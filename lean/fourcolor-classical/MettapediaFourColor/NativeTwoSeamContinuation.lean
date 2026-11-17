import MettapediaFourColor.NativeTwoSeamBudget

/-!
# A repeated-core four-star is a closed case of native strict induction

Both shores are supplied from geometry. Each is independently coloured or
normalizes to a smaller triangular map in the same curvature domain. Native
cleanup returns minimum three before the strict induction hypothesis is
used. Complete child colourings are then reconstructed and aligned jointly.
The other cases of a universal induction are not supplied by this theorem.
-/
namespace FourColor.NativeTwoSeamContinuation

open SimpleGraph Equiv Equiv.Perm Hypermap Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open EulerianSphere EulerianFourStar ReferenceRotationRealization

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E)

/-- The explicit induction hypothesis ranges over every strictly smaller
native map in the geometric domain, independently of a move schedule. -/
def Smaller : Prop := ∀ {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (S : RotationSystem.{0, 0, 0} W F) (core : W),
    Geometry S → (∀ v, 3 ≤ degree S v) →
    (∀ v, v ≠ core → degree S v ≤ 6) →
    (∀ v, v ≠ core → ¬ (rotationPrimalGraph S).Adj core v → 5 ≤ degree S v) →
    (NativeCoreParity.oddOutside S core).card ≤ 12 →
    (∃ v, (rotationPrimalGraph S).Adj core v ∧ degree S v ≤ 4) →
    Nat.card S.D < Nat.card R.D → (rotationPrimalGraph S).Colorable 4

variable (d : R.D) (geometry : Geometry R) (four : degree R (R.vertOf d) = 4)
  (repeated : neighbour R d 0 = neighbour R d 2)
  (oldUpper : ∀ v, v ≠ neighbour R d 0 → degree R v ≤ 6)
  (oldRemote : ∀ v, v ≠ neighbour R d 0 →
    ¬ (rotationPrimalGraph R).Adj (neighbour R d 0) v → 5 ≤ degree R v)
  (oldOdd : (NativeCoreParity.oddOutside R (neighbour R d 0)).card ≤ 12)
  (smaller : Smaller R)

include geometry four repeated oldUpper oldRemote oldOdd smaller in
theorem raw_colour (side : OrbitFace R → Prop) (separates : NativeRepeatedCoreSplit.Cut R d side) :
    (rotationPrimalGraph (NativeTwoSeamNormalization.raw R d repeated side)).Colorable 4 := by
  rcases NativeTwoSeamNormalization.normalize R d geometry four repeated side separates with
    solved | normalized
  · exact solved
  · obtain ⟨F⟩ := normalized
    let : Finite F.Dart := F.finite
    let : Fintype F.Dart := Fintype.ofFinite _
    let : DecidableEq F.Dart := F.decEq
    obtain ⟨point,_⟩ := F.onto
      ((NativeTwoSeamNormalization.raw R d repeated side).vertOf
        (NativeTwoSeamNormalization.rawOuter R d repeated side))
    let S := NativeTwoSeamNormalization.normalized R d repeated side F point
    have colour : (rotationPrimalGraph S).Colorable 4 := by
      rcases NativeTwoSeamBudget.normalized_continuation R d geometry four repeated side
          separates F point oldUpper oldRemote oldOdd with solved | normalized
      · exact solved
      · obtain ⟨next⟩ := normalized
        have size : Nat.card next.map.D ≤ Nat.card S.D := by
          simpa only [Nat.card_eq_fintype_card] using NativeTwoNormalization.size_le S next
        have strict : Nat.card next.map.D < Nat.card R.D := size.trans_lt
          (NativeTwoSeamNormalization.strict_darts R d geometry four repeated side
            separates F point)
        have reduced := smaller next.map next.core next.geometry next.minimum next.upper next.remote
          next.odd next.low strict
        obtain ⟨full,_⟩ := next.reconstruct reduced.some
        exact ⟨full⟩
    obtain ⟨full,_⟩ := NativeRotationFacialNormalization.reconstruct
      (NativeTwoSeamNormalization.raw R d repeated side) F
      (NativeTwoSeamNormalization.raw_cyclic R d geometry repeated side) point colour.some
    exact ⟨full⟩

def shore_colour (side : OrbitFace R → Prop) (separates : NativeRepeatedCoreSplit.Cut R d side) :
    CliqueSeparatorColouring.ColouringOn (rotationPrimalGraph R)
      (NativeFaceShores.left R (NativeRepeatedCoreSplit.boundary R d) side) (Fin 4) := by
  let s := NativeFaceShores.left R (NativeRepeatedCoreSplit.boundary R d) side
  let t := NativeFaceShores.right R (NativeRepeatedCoreSplit.boundary R d) side
  have split := NativeTwoSeamNormalization.shore_split R d geometry four repeated side separates
  have shared := NativeFaceShores.intersection R geometry (NativeRepeatedCoreSplit.boundary R d)
    (NativeRepeatedCoreSplit.cut R d) side (NativeRepeatedCoreSplit.endpoints R d repeated)
    separates
  let iso := NativeInducedShore.graphIso R s (NativeTwoSeamNormalization.rawOuter R d repeated side)
    (NativeTwoSeamShores.incident R d geometry s t split shared)
  let colour := (raw_colour R d geometry four repeated oldUpper oldRemote oldOdd smaller
    side separates).some
  exact SimpleGraph.Coloring.mk (fun v => colour (iso.symm v))
    (fun adjacent => colour.valid (iso.symm.map_rel_iff.mpr adjacent))

include geometry four repeated oldUpper oldRemote oldOdd smaller in
theorem colourable_of_smaller : (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨side,separates,split⟩ := NativeRepeatedCoreSplit.supplied R d geometry four repeated
  let opposite : OrbitFace R → Prop := fun f => ¬ side f
  have reverse : NativeRepeatedCoreSplit.Cut R d opposite := by
    intro x
    have same := separates x
    change R.edgeOf x ∈ NativeRepeatedCoreSplit.cut R d ↔
      (¬ side (dartOrbitFace R x) ∧ ¬ ¬ side (dartOrbitFace R (R.alpha x))) ∨
      (¬ side (dartOrbitFace R (R.alpha x)) ∧ ¬ ¬ side (dartOrbitFace R x))
    tauto
  let left := shore_colour R d geometry four repeated oldUpper oldRemote oldOdd smaller
    side separates
  let right := shore_colour R d geometry four repeated oldUpper oldRemote oldOdd smaller
    opposite reverse
  have right_eq : NativeFaceShores.left R (NativeRepeatedCoreSplit.boundary R d) opposite =
      NativeFaceShores.right R (NativeRepeatedCoreSplit.boundary R d) side := by
    ext v
    simp only [NativeFaceShores.left,NativeFaceShores.right,opposite]
  have right' : CliqueSeparatorColouring.ColouringOn (rotationPrimalGraph R)
      (NativeFaceShores.right R (NativeRepeatedCoreSplit.boundary R d) side) (Fin 4) :=
    right_eq ▸ right
  obtain ⟨_,whole,_,_⟩ := CliqueSeparatorColouring.reconstruct (rotationPrimalGraph R) split
    left right'
  exact ⟨SimpleGraph.Coloring.mk (fun v => whole ⟨v,Finset.mem_univ _⟩)
    (fun adjacent => whole.valid adjacent)⟩

end
end FourColor.NativeTwoSeamContinuation
