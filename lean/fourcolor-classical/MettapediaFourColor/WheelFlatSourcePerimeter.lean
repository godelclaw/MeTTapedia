import MettapediaFourColor.WheelSourceLatticeSupport
import MettapediaFourColor.FlatSourceDevelopment

/-!
# A flat original source region containing a six-wheel has boundary at least thirty

Connected original shores supply the development. Actual wheel and hat
readings supply its line widths. Lattice exits inject into original darts.
-/
namespace FourColor.WheelFlatSourcePerimeter

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open EvenWheelBoundaryReading (Index)
open GoertzelV24RotationCutDartDecomposition

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (geometry : WheelGeometricDomain.Data rotation) (d : G.Dart) (degree : G.degree d.fst = 6)
  (profile : ∀ i : Index 1, G.degree (EvenWheelBoundaryReading.petal rotation d i) = 6)
  (inside : V → Prop) (flat : ∀ v, inside v → G.degree v = 6)
  (hub : inside d.fst)
  (petals : ∀ i : Index 1, inside (EvenWheelBoundaryReading.petal rotation d i))
  (hats : ∀ i : Index 1, inside (CoreWheelEntry.hat rotation geometry d degree profile i))
  (connected : (G.induce {v | inside v}).Connected)
  (outside : (G.induce {v | ¬inside v}).Connected)

include sphere flat hub petals hats connected outside in
theorem supplied : 30 ≤ Fintype.card (BoundaryDart rotation.toRotationSystem inside) := by
  obtain ⟨a,point,aligned,derivative⟩ :=
    FlatSourceDevelopment.supplied rotation sphere inside connected outside flat
  have wide := WheelSourceLatticeSupport.wide rotation sphere geometry d degree profile
    inside flat hub petals hats a point aligned derivative
  have lattice := LatticeBoundarySupply.thirty (SourceDevelopmentBoundary.support point) wide
  exact lattice.trans
    (SourceDevelopmentBoundary.count rotation sphere inside flat a point derivative)

end
end FourColor.WheelFlatSourcePerimeter
