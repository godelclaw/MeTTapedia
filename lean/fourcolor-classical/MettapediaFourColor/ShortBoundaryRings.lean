import MettapediaFourColor.ShortBoundaryHub
import MettapediaFourColor.AngleCircleComplete

/-!
# Twelve large vertices, or thirteen with a crowded hub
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
open Straight.Surround Pay Pay.Angle.Circle

include sphere

/-- Count vertices of degree at least seven. No upper bound is
imposed on their individual degrees or on the size of the graph. -/
theorem twelve_large_colourable (few : (LargeFaces G).card ≤ 12) : G.Colorable 4 :=
  twelve_large_of_palette rotation sphere endgame few

/-- No one induced set of large vertices can meet all four tests. -/
theorem burden_colourable (light : Unburdened G) : G.Colorable 4 :=
  burden_of_palette rotation sphere endgame light

theorem thirteen_hub_colourable (size : (LargeFaces G).card ≤ 13)
    (hub : ∃ v ∈ LargeFaces G, 6 ≤ largeDegree G v) :
    G.Colorable 4 := by
  obtain ⟨v,hv,many⟩ := hub
  exact burden_colourable rotation sphere (hub_clear hv many size)

end
end FourColor.ShortBoundary
