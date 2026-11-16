import MettapediaFourColor.NativeDualCyclicThree
import MettapediaFourColor.NativeCubicCyclicFive

/-!
# Cyclic-five connectivity supplied by an original five/six sphere

The source is the original simple triangular sphere. Its actual dual is
simple, cubic, connected, spherical and bridge-free; its face periods
are the original degrees. Binary face boundaries supply cyclic-three
connectivity and native shore peeling strengthens this to cyclic five.
No distinguished patch, colouring or counterexample minimality is used.
-/
namespace FourColor.NativeFiveSixDual

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality GoertzelV24RotationSystemPrimalGraphBacking
open NativeTriangularDual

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

include degrees in
theorem low (v : V) : 3 ≤ G.degree v := by
  rcases degrees v with five | six <;> omega

local notation "H" => graph rotation sphere
local notation "N" => native rotation sphere
local notation "low₀" => low degrees
local instance dualAdj : DecidableRel (H).Adj := Classical.decRel _

include degrees in
theorem periods (d : (H).Dart) :
    ((data rotation sphere low₀).toRotationSystem.faceOrbit d).card = 5 ∨
      ((data rotation sphere low₀).toRotationSystem.faceOrbit d).card = 6 := by
  obtain ⟨a,rfl⟩ := (primalDartEquiv N (simple rotation sphere low₀)).surjective d
  rw [graph_face_period]
  exact degrees a.fst

include sphere degrees in
theorem cyclic_five : CyclicallyFiveEdgeConnected H :=
  NativeCubicCyclicFive.cyclic_five (data rotation sphere low₀)
    (graph_geometry rotation sphere low₀)
    (NativeDualCyclicThree.cyclic_three rotation sphere low₀)
    (periods rotation sphere degrees)

end
end FourColor.NativeFiveSixDual
