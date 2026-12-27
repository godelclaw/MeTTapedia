import MettapediaFourColor.LocalPortFloodOriginalOrbits
import MettapediaFourColor.NativeFivePortSourceColouring

/-!
# Colour every spherical triangulation with degrees five and six

Use the actual dual. A nontrivial cyclic five-cut supplies the two
shore fields. With no such cut, the graph has the internal connectivity
needed for the wheel argument. Both branches return a Tait colouring
of the very same rotation system.
-/
namespace FourColor.NativeFiveSixComplete

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24RotationCutDartDecomposition GoertzelV24TwoEdgeCutMinimality
open GoertzelV24RotationSystemPrimalGraphBacking GoertzelV24VertexSideReassembly
open L0NativeMinimumPerimeter NativeTriangularDual

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

local notation "H" => graph rotation sphere
local notation "D" => data rotation sphere (NativeFiveSixDual.low degrees)
local instance dualAdj : DecidableRel (H).Adj := NativeFivePortRoles.dualAdj rotation sphere
local notation "RS" => Data.toRotationSystem H D


open scoped Classical in
theorem side_count {W : Type} [Fintype W] {K : SimpleGraph W}
    (cut : ExactSizedCyclicEdgeCut K 5) :
    Nat.card {i // cut.side i} = (exactCutVertexSide cut).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1

include sphere degrees in
theorem tait : RotationSystemTaitColorable RS := by
  by_cases six : CubicDualInternallySixConnected H
  · exact Augment.Local.Port.Height.Flood.five_six_orbits D
      (graph_geometry rotation sphere (NativeFiveSixDual.low degrees))
      six (NativeFiveSixDual.periods rotation sphere degrees)
  have five := NativeFiveSixDual.cyclic_five rotation sphere degrees
  obtain ⟨cut, large, other⟩ : ∃ cut : ExactSizedCyclicEdgeCut H 5,
      5 < (exactCutVertexSide cut).card ∧ 5 < (exactCutVertexSide cut.compl).card := by
    by_contra! h
    apply six
    refine ⟨five,fun cut => ?_⟩
    exact or_iff_not_imp_left.mpr fun k => h cut (Nat.lt_of_not_ge k)
  apply NativeFivePortSourceColouring.tait_of_cut rotation sphere degrees cut
  · exact (side_count cut).symm ▸ large
  change 6 ≤ Nat.card {f // cut.compl.side f}
  rw [side_count]
  exact other

include sphere degrees in
theorem colourable : G.Colorable 4 :=
  NativeFivePortSourceColouring.original_colourable rotation sphere degrees
    (tait rotation sphere degrees)

end
end FourColor.NativeFiveSixComplete
