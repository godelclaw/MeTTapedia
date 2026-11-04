import MettapediaFourColor.NativeRefinementEdgeCorners
import MettapediaFourColor.NativeChartSeparation

/-!
# The actual vertices of a rooted native triangular face

Rooting a cell at an original dart fixes its ordered corners to that dart's
source, target and opposite vertex. No reflected frame is introduced.
-/

namespace FourColor.NativeTriangularCharts

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence EulerianSphere NativeCorridorFlanks

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (root : OrbitFace rotation.toRotationSystem → G.Dart)
  (root_face : ∀ f, dartOrbitFace rotation.toRotationSystem (root f) = f)

theorem root_corner_zero (f : OrbitFace rotation.toRotationSystem) :
    (labels rotation.toRotationSystem (ofSimple rotation sphere) root root_face).vertex (f,0) =
      (root f).fst := rfl

theorem root_corner_one (f : OrbitFace rotation.toRotationSystem) :
    (labels rotation.toRotationSystem (ofSimple rotation sphere) root root_face).vertex (f,1) =
      (root f).snd := by
  exact (side_target rotation.toRotationSystem (ofSimple rotation sphere) root root_face f 0).symm

theorem root_corner_two (f : OrbitFace rotation.toRotationSystem) :
    (labels rotation.toRotationSystem (ofSimple rotation sphere) root root_face).vertex (f,2) =
      third G rotation (root f) := by
  have eq := congrFun (edge_corners_reading G rotation sphere root root_face f 0) (2 : Fin 4)
  exact eq

include sphere in
theorem third_adjacent_source (d : G.Dart) : G.Adj (third G rotation d) d.fst := by
  let R := rotation.toRotationSystem
  have target (e : G.Dart) : (R.phi e).fst = e.snd := R.vert_phi_eq_vert_alpha e
  have closing := congrArg (fun e : G.Dart => e.fst)
    (EulerianDartGeometry.triangular R (ofSimple rotation sphere) d)
  rw [target] at closing
  have adjacent := (R.phi (R.phi d)).adj
  rw [target, closing] at adjacent
  exact adjacent

theorem third_adjacent_target (d : G.Dart) : G.Adj d.snd (third G rotation d) := by
  have adjacent := (rotation.toRotationSystem.phi d).adj
  have target := rotation.toRotationSystem.vert_phi_eq_vert_alpha d
  change (rotation.toRotationSystem.phi d).fst = d.snd at target
  rwa [target] at adjacent

end
end FourColor.NativeTriangularCharts
