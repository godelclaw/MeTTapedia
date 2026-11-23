import MettapediaFourColor.CoreWheelSimpleAway
import MettapediaFourColor.OriginalWheelNativeDomain
import MettapediaFourColor.OriginalWheelConnectedFibres

/-!
# Original spheres enter the native induction domain with off-core simplicity

The actual edge projection into the original simple sphere supplies the
new invariant at the same geometrically chosen low-fringe entry. Minimum
three, the twelve-odd budget and strict original dart descent are retained.
The original complete-colouring reconstruction remains available unchanged.
-/
namespace FourColor.OriginalWheelSimpleEntry

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness OriginalWheelFacialEntry

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (source : Data G)

local instance (entry : Entry source) : Finite entry.normal.Dart := entry.normal.finite
local instance (entry : Entry source) : Fintype entry.normal.Dart := Fintype.ofFinite _
local instance (entry : Entry source) : DecidableEq entry.normal.Dart := entry.normal.decEq
local instance (entry : Entry source) : Finite (plain source entry).normal.Dart :=
  entry.normal.finite
local instance (entry : Entry source) : Fintype (plain source entry).normal.Dart :=
  Fintype.ofFinite _
local instance (entry : Entry source) : DecidableEq (plain source entry).normal.Dart :=
  entry.normal.decEq

abbrev marker (sphere : SphericalSixStarSupply.Sphere G source) (entry : Entry source) :=
  OriginalWheelConnectedFibres.coreVertex source entry.geometry entry.point entry.six
    entry.profile (by decide) entry.normal.toForm sphere

theorem supplied_of_star (sphere : SphericalSixStarSupply.Sphere G source)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (star : SixStarCounting.AllSixStar G) : G.Colorable 4 ∨
      ∃ entry : Entry source, ∃ point : entry.normal.Dart,
        let R := rotation source entry
        let core := R.vertOf (R.alpha point)
        EulerianSphere.Geometry R ∧ (∀ v, 3 ≤ EulerianSphere.degree R v) ∧
          Nat.card R.D < Nat.card G.Dart ∧
          EulerianSphere.degree R (R.vertOf point) ≤ 4 ∧
          (∀ v, v ≠ core → EulerianSphere.degree R v ≤ 6) ∧
          (∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v →
            5 ≤ EulerianSphere.degree R v) ∧
          (NativeCoreCurvature.remoteFive R core).card ≤ 12 ∧
          (NativeCoreParity.oddOutside R core).card ≤ 12 ∧ NativeSimpleCore.Away R core ∧
          core = marker source sphere entry := by
  rcases original_alternative_of_star source sphere degrees star with solved | normalized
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
    have simple := CoreWheelSimpleAway.supplied source entry.geometry entry.point entry.six
      entry.profile (by decide) F sphere outer core coreLabel
    refine Or.inr ⟨entry,point,?_⟩
    dsimp only
    exact ⟨OriginalWheelNativeSphere.geometry source (plain source entry),
      OriginalWheelNativeDomain.minimum source sphere degrees entry,
      OriginalWheelNativeSphere.strict_darts source (plain source entry),
      lowBound,frame.1,frame.2.1,frame.2.2,odd,simple,L.injective
        (coreLabel.trans (L.apply_symm_apply _).symm)⟩

theorem supplied (sphere : SphericalSixStarSupply.Sphere G source)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (large : 72 < Fintype.card V) : G.Colorable 4 ∨
      ∃ entry : Entry source, ∃ point : entry.normal.Dart,
        let R := rotation source entry
        let core := R.vertOf (R.alpha point)
        EulerianSphere.Geometry R ∧ (∀ v, 3 ≤ EulerianSphere.degree R v) ∧
          Nat.card R.D < Nat.card G.Dart ∧
          EulerianSphere.degree R (R.vertOf point) ≤ 4 ∧
          (∀ v, v ≠ core → EulerianSphere.degree R v ≤ 6) ∧
          (∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v →
            5 ≤ EulerianSphere.degree R v) ∧
          (NativeCoreCurvature.remoteFive R core).card ≤ 12 ∧
          (NativeCoreParity.oddOutside R core).card ≤ 12 ∧ NativeSimpleCore.Away R core := by
  have star := SphericalSixStarSupply.supply_of_twelve G degrees
    (SphericalSixStarSupply.defects_twelve G source sphere degrees) large
  rcases supplied_of_star source sphere degrees star with solved | pending
  · exact Or.inl solved
  · obtain ⟨e,d,hg,hm,hs,hl,hu,hr,hf,ho,ha,_⟩ := pending
    exact Or.inr ⟨e,d,hg,hm,hs,hl,hu,hr,hf,ho,ha⟩

end
end FourColor.OriginalWheelSimpleEntry
