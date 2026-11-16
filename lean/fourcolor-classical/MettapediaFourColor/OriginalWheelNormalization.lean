import MettapediaFourColor.CoreWheelNormalization

/-!
# Original five/six spheres supply a strict triangular native output

An unfilled five-cycle is independently solved by the native shore theorem.
Otherwise Euler supplies an all-six wheel and its geometric recognizer.
Digon normalization constructs a faithful triangular native carrier with
fewer original darts. Complete colourings reconstruct all source edges.
Continuation of the smaller map and the small-source branch are separate.
-/
namespace FourColor.OriginalWheelNormalization

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)

structure Entry where
  geometry : WheelGeometricDomain.Data rotation
  point : G.Dart
  six : G.degree point.fst = 1 + 5
  profile : ∀ i : EvenWheelBoundaryReading.Index 1,
    G.degree (EvenWheelBoundaryReading.petal rotation point i) = 6
  normal : CoreWheelNormalization.Form rotation geometry point six profile
    (by decide : Even (1 + 5))

omit [DecidableEq V] in
theorem strict_darts (entry : Entry rotation) :
    Nat.card entry.normal.Dart < Nat.card G.Dart :=
  CoreWheelNormalization.strict_darts rotation entry.geometry entry.point entry.six
    entry.profile (by decide) entry.normal

theorem reconstruct (sphere : SphericalSixStarSupply.Sphere G rotation)
    (entry : Entry rotation) (k : entry.normal.Dart → Color)
    (proper : entry.normal.map.GraphColoring k) :
    ∃ C : G.Coloring Color, ∀ e,
      let P := CoreWheelEntry.occurrence rotation entry.geometry entry.point entry.six
        entry.profile (by decide : Even (1 + 5))
      (∀ j, (entry.normal.projection e).val.fst ≠ P.petal j) →
        C (entry.normal.projection e).val.fst = k e := by
  obtain ⟨C,full,observed,unchanged⟩ := CoreWheelNormalization.reconstruct rotation
    entry.geometry entry.point entry.six entry.profile (by decide) sphere entry.normal k proper
  refine ⟨full,?_⟩
  intro e
  dsimp only
  intro away
  exact (unchanged _ away).trans (observed e)

theorem original_alternative (sphere : SphericalSixStarSupply.Sphere G rotation)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (large : 72 < Fintype.card V) : G.Colorable 4 ∨ Nonempty (Entry rotation) := by
  rcases NativeFiveSixColouringAlternative.colourable_or_filled rotation sphere degrees with
    solved | filled
  · exact Or.inl solved
  · obtain ⟨hub,six,neighbours⟩ := SphericalSixStarSupply.supply_of_twelve G degrees
      (SphericalSixStarSupply.defects_twelve G rotation sphere degrees) large
    obtain ⟨v,edge⟩ := (G.degree_pos_iff_exists_adj hub).mp (by omega)
    let point : G.Dart := ⟨(hub,v),edge⟩
    have degree : G.degree point.fst = 1 + 5 := six
    have profile (i : EvenWheelBoundaryReading.Index 1) :
        G.degree (EvenWheelBoundaryReading.petal rotation point i) = 6 :=
      neighbours _ (EvenWheelBoundaryReading.petal_adjacent rotation point i)
    let geometry := OriginalWheelSupply.geometry rotation sphere degrees filled
    rcases CoreWheelNormalization.supplied rotation geometry point degree profile
        (by decide) sphere with solved | normalized
    · obtain ⟨C⟩ := solved
      let P := CoreWheelEntry.occurrence rotation geometry point degree profile
        (by decide : Even (1 + 5))
      let full := JointWheelReconstruction.reconstruct (CoreWheelRemote.family P)
        (CoreWheelRemote.separated P) C
      exact Or.inl ⟨G.recolorOfEmbedding
        (Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)).toEmbedding full⟩
    · obtain ⟨normal⟩ := normalized
      exact Or.inr ⟨⟨geometry,point,degree,profile,normal⟩⟩

end
end FourColor.OriginalWheelNormalization
