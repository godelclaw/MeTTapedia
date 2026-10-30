import MettapediaFourColor.EulerianColouring

/-!
# The intrinsic Eulerian theorem on simple graphs

The input is an actual cyclic rotation of the graph's darts, triangular
facial orbits and Euler characteristic two. Evenness is the ordinary graph
degree condition. All intermediate reductions retain their separate edge
occurrences in the loopless multigraph representation.
-/

namespace FourColor.EulerianSimpleColouring

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] [G.LocallyFinite]

theorem primal (rotation : SimpleGraphDartRotation.Data G) :
    rotationPrimalGraph rotation.toRotationSystem = G := by
  ext u v
  constructor
  · rintro ⟨d,rfl,rfl⟩
    exact d.adj
  · intro adjacent
    exact ⟨⟨(u,v),adjacent⟩,rfl,rfl⟩

theorem degree (rotation : SimpleGraphDartRotation.Data G) (v : V) :
    EulerianSphere.degree rotation.toRotationSystem v = G.degree v := by
  change (Finset.univ.filter fun d : G.Dart => d.fst = v).card = G.degree v
  rw [G.dart_fst_fiber_card_eq_degree]
  exact G.degree_instance_independent v _ _

theorem three_colourable (rotation : SimpleGraphDartRotation.Data G)
    (sphere : SphericalSixStarSupply.Sphere G rotation)
    (even : ∀ v, Even (G.degree v)) : G.Colorable 3 := by
  rw [← primal G rotation]
  exact EulerianColouring.three_colourable rotation.toRotationSystem
    (EulerianSphere.ofSimple rotation sphere)
    (fun v => by simpa only [degree] using even v)

theorem four_colourable (rotation : SimpleGraphDartRotation.Data G)
    (sphere : SphericalSixStarSupply.Sphere G rotation)
    (even : ∀ v, Even (G.degree v)) : G.Colorable 4 :=
  SimpleGraph.Colorable.mono (by decide) (three_colourable G rotation sphere even)

end
end FourColor.EulerianSimpleColouring
