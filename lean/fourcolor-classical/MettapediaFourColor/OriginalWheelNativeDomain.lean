import MettapediaFourColor.CoreWheelFacialDomain
import MettapediaFourColor.OriginalWheelFacialEntry

/-!
# Original geometry enters the native continuation domain

The original source supplies minimum degree three and the total twelve-odd
budget together with the actual smaller sphere and its low core neighbour.
Palette transport preserves the entire shared colouring and every retained
observation. Choosing the next operation and closing the terminal cases
remain separate geometric obligations.
-/
namespace FourColor.OriginalWheelNativeDomain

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

theorem minimum (sphere : SphericalSixStarSupply.Sphere G source)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6) (entry : Entry source) :
    ∀ v, 3 ≤ EulerianSphere.degree (rotation source entry) v := by
  let P := CoreWheelEntry.occurrence source entry.geometry entry.point entry.six
    entry.profile (by decide : Even (1+5))
  let L := NativeWheelCurvature.labels source entry.geometry entry.point entry.six
    entry.profile (by decide) entry.normal.toForm sphere
  let core := L.symm (CoreWheelRemote.quotient P P.hub)
  exact CoreWheelFacialDomain.minimum source entry.geometry entry.point entry.six
    entry.profile (by decide) entry.normal sphere
    (OriginalWheelNativeSphere.point source (plain source entry)) degrees core
    (L.apply_symm_apply _)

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
          (NativeCoreParity.oddOutside R core).card ≤ 12 := by
  rcases OriginalWheelFacialEntry.supplied source sphere degrees large with
    solved | ⟨entry,point,geometry,strict,low,upper,remote,fives,odd⟩
  · exact Or.inl solved
  · exact Or.inr ⟨entry,point,geometry,minimum source sphere degrees entry,
      strict,low,upper,remote,fives,odd⟩

def palette : Color ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)

theorem reconstruct (sphere : SphericalSixStarSupply.Sphere G source)
    (entry : Entry source)
    (colour : (rotationPrimalGraph (rotation source entry)).Coloring (Fin 4)) :
    ∃ full : G.Coloring (Fin 4), ∀ e,
      let P := CoreWheelEntry.occurrence source entry.geometry entry.point entry.six
        entry.profile (by decide : Even (1 + 5))
      (∀ j, (entry.normal.projection e).val.fst ≠ P.petal j) →
        full (entry.normal.projection e).val.fst = colour ((rotation source entry).vertOf e) := by
  let native := (rotationPrimalGraph (rotation source entry)).recolorOfEmbedding
    palette.symm.toEmbedding colour
  obtain ⟨full,agrees⟩ := OriginalWheelFacialEntry.reconstruct source sphere entry native
  refine ⟨G.recolorOfEmbedding palette.toEmbedding full,?_⟩
  intro e
  dsimp only
  intro kept
  change palette (full (entry.normal.projection e).val.fst) = colour _
  rw [agrees e kept]
  exact palette.apply_symm_apply _

end
end FourColor.OriginalWheelNativeDomain
