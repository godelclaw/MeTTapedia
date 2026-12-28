import MettapediaFourColor.ShortBoundaryEraseMap

/-!
# Up to three vertices of arbitrary degree above six
-/
namespace FourColor.ShortBoundary

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24RotationCutDartDecomposition GoertzelV24TwoEdgeCutMinimality
open GoertzelV24RotationSystemPrimalGraphBacking GoertzelV24VertexSideReassembly
open GoertzelV24RotationSystemPrimalFaceTransport GoertzelV24SimpleGraphTaitBridge
open L0NativeMinimumPerimeter
open IntrinsicCliqueAtoms FourCycleDescent NativeTriangularDual
open GoertzelV24FaceBoundaryLinearAlgebra GoertzelV24OrbitFaceCycleSpaceEquality
open GoertzelV24PrimalCycleSpace

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)

open Augment.Local Augment.Local.Port.Height.Flood

omit [DecidableEq V] in
theorem large_below {W : Type} [Fintype W] {K : SimpleGraph W} (cut : Below G K) :
    (LargeFaces K).card ≤ (LargeFaces G).card := by
  obtain ⟨i,m⟩ := cut
  apply large_map i i.injective
  intro x
  have le := m x
  rwa [ncardDegree,ncardDegree] at le

omit [DecidableEq V] in
theorem FewerDarts.boundary (h : FewerDarts G) : Smaller G := by
  intro W _ _ K r geo lt cut
  exact h K r geo lt (large_below cut)

omit [Fintype V] [DecidableEq V] in
theorem three_large_descent (n : ℕ) :
    ∀ {W : Type} [Fintype W] [DecidableEq W] (B : SimpleGraph W)
      (r : Data B), SphericalSixStarSupply.Sphere B r →
      (LargeFaces B).card ≤ 3 → Nat.card B.Dart = n → B.Colorable 4 := by
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro W _ _ B r geo few count
  have smaller : FewerDarts B := by
    intro U _ _ K t s lt m
    exact ih _ (lt.trans_eq count) K t s (m.trans few) rfl
  by_contra no
  have reduced := FourCycleDescent.core r geo smaller.boundary no
  have cap := caps r geo reduced smaller.boundary no
  exact no (erase_reduced r geo reduced cap smaller (by omega) (Straight.Surround.three_room few))

include sphere in
theorem three_large_colourable (few : (LargeFaces G).card ≤ 3) : G.Colorable 4 :=
  three_large_descent _ G rotation sphere few rfl

end
end FourColor.ShortBoundary
