import MettapediaFourColor.OriginalWheelNativeSphere
import MettapediaFourColor.CoreWheelLowNormalization

/-!
# Original five/six geometry supplies a low fringe in the actual native sphere

Euler and the native wheel recognizer supply the source operation. Two
prescribed digon suppressions and terminating normalization produce the
smaller spherical map with a vertex of actual degree at most four adjacent
to the contracted core. Every complete smaller colouring reconstructs all
original edges. Universal continuation and small sources remain separate.
-/
namespace FourColor.OriginalWheelLowEntry

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)

local instance (entry : OriginalWheelNormalization.Entry rotation) :
    Finite entry.normal.Dart := entry.normal.finite
local instance (entry : OriginalWheelNormalization.Entry rotation) :
    Fintype entry.normal.Dart := Fintype.ofFinite _
local instance (entry : OriginalWheelNormalization.Entry rotation) :
    DecidableEq entry.normal.Dart := entry.normal.decEq

theorem supplied (sphere : SphericalSixStarSupply.Sphere G rotation)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (large : 72 < Fintype.card V) : G.Colorable 4 ∨
      ∃ entry : OriginalWheelNormalization.Entry rotation, ∃ point : entry.normal.Dart,
        let R := OriginalWheelNativeSphere.rotation rotation entry
        let P := CoreWheelEntry.occurrence rotation entry.geometry entry.point entry.six
          entry.profile (by decide : Even (1 + 5))
        EulerianSphere.Geometry R ∧ Nat.card R.D < Nat.card G.Dart ∧
          EulerianSphere.degree R (R.vertOf point) ≤ 4 ∧
          CoreWheelRemote.quotient P (entry.normal.projection (R.alpha point)).val.fst =
            CoreWheelRemote.quotient P P.hub := by
  rcases NativeFiveSixColouringAlternative.colourable_or_filled rotation sphere degrees with
    solved | filled
  · exact Or.inl solved
  · obtain ⟨hub,six,neighbours⟩ := SphericalSixStarSupply.supply_of_twelve G degrees
      (SphericalSixStarSupply.defects_twelve G rotation sphere degrees) large
    obtain ⟨v,edge⟩ := (G.degree_pos_iff_exists_adj hub).mp (by omega)
    let sourcePoint : G.Dart := ⟨(hub,v),edge⟩
    have degree : G.degree sourcePoint.fst = 1 + 5 := six
    have profile (i : EvenWheelBoundaryReading.Index 1) :
        G.degree (EvenWheelBoundaryReading.petal rotation sourcePoint i) = 6 :=
      neighbours _ (EvenWheelBoundaryReading.petal_adjacent rotation sourcePoint i)
    let geometry := OriginalWheelSupply.geometry rotation sphere degrees filled
    have upper (x : V) : G.degree x ≤ 6 := by rcases degrees x with h | h <;> omega
    rcases CoreWheelLowNormalization.supplied_low rotation geometry sourcePoint degree profile
        (by decide) sphere upper 0 with solved | normalized
    · obtain ⟨C⟩ := solved
      let P := CoreWheelEntry.occurrence rotation geometry sourcePoint degree profile
        (by decide : Even (1 + 5))
      let full := JointWheelReconstruction.reconstruct (CoreWheelRemote.family P)
        (CoreWheelRemote.separated P) C
      exact Or.inl ⟨G.recolorOfEmbedding
        (Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)).toEmbedding full⟩
    · obtain ⟨F,point,at_free,at_core,low⟩ := normalized
      let entry : OriginalWheelNormalization.Entry rotation :=
        ⟨geometry,sourcePoint,degree,profile,F⟩
      refine Or.inr ⟨entry,point,OriginalWheelNativeSphere.geometry rotation entry,
        OriginalWheelNativeSphere.strict_darts rotation entry,?_,at_core⟩
      exact low (OriginalWheelNativeSphere.point rotation entry)

end
end FourColor.OriginalWheelLowEntry
