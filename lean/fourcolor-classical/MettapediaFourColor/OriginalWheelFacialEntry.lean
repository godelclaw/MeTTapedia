import MettapediaFourColor.CoreWheelFacialParity
import MettapediaFourColor.OriginalWheelNativeSphere

/-!
# Original spheres supply a native core with twelve total odd vertices

The facial normalizer strengthens the actual original-source entry.
It retains native edge identities and all original triangular-face
incidences. The total odd budget includes the fringe, and every complete
native colouring reconstructs the original sphere. Universal continuation
and the original small-source cases remain separate.
-/
namespace FourColor.OriginalWheelFacialEntry

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (source : Data G)

structure Entry where
  geometry : WheelGeometricDomain.Data source
  point : G.Dart
  six : G.degree point.fst = 1 + 5
  profile : ∀ i : EvenWheelBoundaryReading.Index 1,
    G.degree (EvenWheelBoundaryReading.petal source point i) = 6
  normal : CoreWheelFacialNormalization.Form source geometry point six profile
    (by decide : Even (1 + 5))

def plain (entry : Entry source) : OriginalWheelNormalization.Entry source :=
  ⟨entry.geometry,entry.point,entry.six,entry.profile,entry.normal.toForm⟩

local instance (entry : Entry source) : Finite entry.normal.Dart := entry.normal.finite
local instance (entry : Entry source) : Fintype entry.normal.Dart := Fintype.ofFinite _
local instance (entry : Entry source) : DecidableEq entry.normal.Dart := entry.normal.decEq
local instance (entry : Entry source) : Finite (plain source entry).normal.Dart :=
  entry.normal.finite
local instance (entry : Entry source) : Fintype (plain source entry).normal.Dart :=
  Fintype.ofFinite _
local instance (entry : Entry source) : DecidableEq (plain source entry).normal.Dart :=
  entry.normal.decEq

abbrev rotation (entry : Entry source) :=
  OriginalWheelNativeSphere.rotation source (plain source entry)

theorem original_alternative_of_star (sphere : SphericalSixStarSupply.Sphere G source)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (star : SixStarCounting.AllSixStar G) : G.Colorable 4 ∨ Nonempty (Entry source) := by
  rcases NativeFiveSixColouringAlternative.colourable_or_filled source sphere degrees with
    solved | filled
  · exact Or.inl solved
  · obtain ⟨hub,six,neighbours⟩ := star
    obtain ⟨v,edge⟩ := (G.degree_pos_iff_exists_adj hub).mp (by omega)
    let point : G.Dart := ⟨(hub,v),edge⟩
    have degree : G.degree point.fst = 1 + 5 := six
    have profile (i : EvenWheelBoundaryReading.Index 1) :
        G.degree (EvenWheelBoundaryReading.petal source point i) = 6 :=
      neighbours _ (EvenWheelBoundaryReading.petal_adjacent source point i)
    let geometry := OriginalWheelSupply.geometry source sphere degrees filled
    rcases CoreWheelFacialNormalization.supplied source geometry point degree profile
        (by decide) sphere with solved | normalized
    · obtain ⟨C⟩ := solved
      let P := CoreWheelEntry.occurrence source geometry point degree profile
        (by decide : Even (1 + 5))
      let full := JointWheelReconstruction.reconstruct (CoreWheelRemote.family P)
        (CoreWheelRemote.separated P) C
      exact Or.inl ⟨G.recolorOfEmbedding
        (Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)).toEmbedding full⟩
    · obtain ⟨normal⟩ := normalized
      exact Or.inr ⟨⟨geometry,point,degree,profile,normal⟩⟩

theorem original_alternative (sphere : SphericalSixStarSupply.Sphere G source)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (large : 72 < Fintype.card V) : G.Colorable 4 ∨ Nonempty (Entry source) :=
  original_alternative_of_star source sphere degrees
    (SphericalSixStarSupply.supply_of_twelve G degrees
      (SphericalSixStarSupply.defects_twelve G source sphere degrees) large)

theorem supplied (sphere : SphericalSixStarSupply.Sphere G source)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (large : 72 < Fintype.card V) : G.Colorable 4 ∨
      ∃ entry : Entry source, ∃ point : entry.normal.Dart,
        let R := rotation source entry
        let core := R.vertOf (R.alpha point)
        EulerianSphere.Geometry R ∧ Nat.card R.D < Nat.card G.Dart ∧
          EulerianSphere.degree R (R.vertOf point) ≤ 4 ∧
          (∀ v, v ≠ core → EulerianSphere.degree R v ≤ 6) ∧
          (∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v →
            5 ≤ EulerianSphere.degree R v) ∧
          (NativeCoreCurvature.remoteFive R core).card ≤ 12 ∧
          (NativeCoreParity.oddOutside R core).card ≤ 12 := by
  rcases original_alternative source sphere degrees large with solved | normalized
  · exact Or.inl solved
  · obtain ⟨entry⟩ := normalized
    let P := CoreWheelEntry.occurrence source entry.geometry entry.point entry.six
      entry.profile (by decide : Even (1+5))
    let q := CoreWheelRemote.quotient P
    let F := entry.normal
    let outer := OriginalWheelNativeSphere.point source (plain source entry)
    let R := rotation source entry
    let L := NativeWheelCurvature.labels source entry.geometry entry.point entry.six
      entry.profile (by decide) F.toForm sphere
    have away := JointWheelQuotient.quotient_free_ne_hub
      (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () 0
    have petal := JointWheelQuotient.quotient_petal
      (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () 0
    have adjacent : (CoreWheelRemote.graph P).Adj (q (P.free 0)) (q P.hub) := by
      have edge := SimpleGraph.map_adj_apply' (f := q) (P.free_adj 0).symm
        (fun same => away (same.trans petal))
      change (G.map q).Adj (q (P.free 0)) (q P.hub)
      rw [← (show q (P.petal 0) = q P.hub from petal)]
      exact edge
    obtain ⟨point,atFree,atCore⟩ := (F.edges _ _).mp adjacent
    let core := R.vertOf (R.alpha point)
    have coreLabel : L core = q P.hub := by
      change q (F.projection (F.map.edge point)).val.fst = q P.hub
      exact atCore
    have low := CoreWheelFacialParity.degree_loss source entry.geometry entry.point
      entry.six entry.profile (by decide) F sphere outer point (P.free 0) away atFree
    have found : ∃ i, P.free 0 = P.free i := ⟨0,rfl⟩
    rw [ite_eq_left found] at low
    change EulerianSphere.degree R (R.vertOf point) + 2 = G.degree (P.free 0) at low
    have old := degrees (P.free 0)
    have lowBound : EulerianSphere.degree R (R.vertOf point) ≤ 4 := by
      rcases old with five | six <;> omega
    have frame := NativeWheelCurvature.frame source entry.geometry entry.point entry.six
      entry.profile (by decide) F.toForm outer sphere degrees core coreLabel
    have odd := CoreWheelFacialParity.total_odd source entry.geometry entry.point entry.six
      entry.profile (by decide) F sphere degrees outer core coreLabel
    refine Or.inr ⟨entry,point,?_⟩
    dsimp only
    exact ⟨OriginalWheelNativeSphere.geometry source (plain source entry),
      OriginalWheelNativeSphere.strict_darts source (plain source entry),
      lowBound,frame.1,frame.2.1,frame.2.2,odd⟩

theorem reconstruct (sphere : SphericalSixStarSupply.Sphere G source)
    (entry : Entry source)
    (colour : (rotationPrimalGraph (rotation source entry)).Coloring Color) :
    ∃ full : G.Coloring Color, ∀ e,
      let P := CoreWheelEntry.occurrence source entry.geometry entry.point entry.six
        entry.profile (by decide : Even (1 + 5))
      (∀ j, (entry.normal.projection e).val.fst ≠ P.petal j) →
        full (entry.normal.projection e).val.fst = colour ((rotation source entry).vertOf e) :=
  OriginalWheelNativeSphere.reconstruct source sphere (plain source entry) colour

end
end FourColor.OriginalWheelFacialEntry
