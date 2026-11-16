import MettapediaFourColor.OriginalWheelNormalization
import MettapediaFourColor.NativeTriangularRealization

/-!
# Original wheel geometry supplies a smaller native spherical map

This source consumer composes Euler's wheel supply, the exact retained
carrier, terminating digon normalization and the literal rotation-system
realization. All triangular faces, connectedness and Euler balance are
proved for the output. A complete colouring reconstructs the source.
The output need not be simple, and a further reduction is not assumed.
-/
namespace FourColor.OriginalWheelNativeSphere

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (source : Data G)

local instance (entry : OriginalWheelNormalization.Entry source) :
    Finite entry.normal.Dart := entry.normal.finite
local instance (entry : OriginalWheelNormalization.Entry source) :
    Fintype entry.normal.Dart := Fintype.ofFinite _
local instance (entry : OriginalWheelNormalization.Entry source) :
    DecidableEq entry.normal.Dart := entry.normal.decEq

def point (entry : OriginalWheelNormalization.Entry source) : entry.normal.Dart :=
  (entry.normal.onto (CoreWheelRemote.quotient
    (CoreWheelEntry.occurrence source entry.geometry entry.point entry.six
      entry.profile (by decide)) entry.point.fst)).choose

abbrev rotation (entry : OriginalWheelNormalization.Entry source) :=
  NativeTriangularRealization.rotation entry.normal (point source entry)

omit [DecidableEq V] in
theorem geometry (entry : OriginalWheelNormalization.Entry source) :
    EulerianSphere.Geometry (rotation source entry) :=
  NativeTriangularRealization.geometry entry.normal (point source entry)

omit [DecidableEq V] in
theorem strict_darts (entry : OriginalWheelNormalization.Entry source) :
    Nat.card (rotation source entry).D < Nat.card G.Dart :=
  OriginalWheelNormalization.strict_darts source entry

theorem supplied (sphere : SphericalSixStarSupply.Sphere G source)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (large : 72 < Fintype.card V) : G.Colorable 4 ∨
      ∃ entry : OriginalWheelNormalization.Entry source,
        EulerianSphere.Geometry (rotation source entry) ∧
          Nat.card (rotation source entry).D < Nat.card G.Dart := by
  rcases OriginalWheelNormalization.original_alternative source sphere degrees large with
    solved | normalized
  · exact Or.inl solved
  · obtain ⟨entry⟩ := normalized
    exact Or.inr ⟨entry,geometry source entry,strict_darts source entry⟩

theorem reconstruct (sphere : SphericalSixStarSupply.Sphere G source)
    (entry : OriginalWheelNormalization.Entry source)
    (C : (rotationPrimalGraph (rotation source entry)).Coloring Color) :
    ∃ full : G.Coloring Color, ∀ e,
      let P := CoreWheelEntry.occurrence source entry.geometry entry.point entry.six
        entry.profile (by decide : Even (1 + 5))
      (∀ j, (entry.normal.projection e).val.fst ≠ P.petal j) →
        full (entry.normal.projection e).val.fst = C ((rotation source entry).vertOf e) :=
  OriginalWheelNormalization.reconstruct source sphere entry _
    (NativeTriangularRealization.graph_colouring entry.normal (point source entry) C)

end
end FourColor.OriginalWheelNativeSphere
