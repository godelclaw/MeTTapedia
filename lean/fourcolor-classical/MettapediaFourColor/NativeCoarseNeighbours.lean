import MettapediaFourColor.NativeCoarseTriangulation
import Mettapedia.GraphTheory.FourColor.TriangularRefinementNeighbourhoods

/-!
# Distinct neighbours of native triangular cells

If two sides of a triangular cell crossed into the same cell, the shared
corner would have a vertex-rotation period of two. Minimum degree three
excludes this. Thus coarse neighbour separation follows from the original
geometry, rather than being an independent constructor hypothesis.
-/

namespace FourColor.NativeTriangularCharts

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence EulerianSphere EulerianDartGeometry
open TriangularRefinementNeighbourhoods Equiv Equiv.Perm

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geometry : Geometry R)
  (root : OrbitFace R → R.D) (root_face : ∀ f, dartOrbitFace R (root f) = f)

include geometry root_face

theorem same_face_same_source {d e : R.D}
    (face : dartOrbitFace R d = dartOrbitFace R e)
    (source : R.vertOf d = R.vertOf e) : d = e := by
  obtain ⟨⟨f, i⟩, rfl⟩ := (chart R geometry root root_face).surjective d
  obtain ⟨⟨g, j⟩, rfl⟩ := (chart R geometry root root_face).surjective e
  rw [chart_face, chart_face] at face
  change f = g at face
  subst g
  have same := side_vertices_injective R geometry root root_face f source
  change i = j at same
  subst j
  rfl

theorem opposite_consecutive_separate
    (minimum : ∀ v, 3 ≤ degree R v) (d : R.D) :
    dartOrbitFace R (R.alpha d) ≠ dartOrbitFace R (R.alpha (R.phi d)) := by
  intro same
  have face : dartOrbitFace R (R.phi (R.alpha (R.phi d))) =
      dartOrbitFace R (R.alpha d) :=
    (dartOrbitFace_phi_eq R _).trans same.symm
  have source : R.vertOf (R.phi (R.alpha (R.phi d))) = R.vertOf (R.alpha d) := by
    rw [R.vert_phi_eq_vert_alpha, R.alpha_involutive, R.vert_phi_eq_vert_alpha]
  have period := same_face_same_source R geometry root root_face face source
  have period' : (R.rho ^ 2) (R.alpha d) = R.alpha d := by
    simpa only [RotationSystem.phi_apply, R.alpha_involutive, pow_two, Perm.mul_apply]
      using period
  have cycle := vertex_cycle R geometry (R.vertOf (R.alpha d))
  have divides := (cycle.pow_apply_eq (by simp [RotationSystem.dartsAt])).mp period'
  have lower := minimum (R.vertOf (R.alpha d))
  have upper := Nat.le_of_dvd (by decide : 0 < 2) divides
  change degree R (R.vertOf (R.alpha d)) ≤ 2 at upper
  omega

theorem coarse_neighbours_distinct
    (minimum : ∀ v, 3 ≤ degree R v) :
    CoarseNeighboursDistinct (coarse R geometry root root_face) := by
  intro f i j same
  have face : dartOrbitFace R (R.alpha (side R root f i)) =
      dartOrbitFace R (R.alpha (side R root f j)) := by
    change dartOrbitFace R (R.alpha (chart R geometry root root_face (f, i))) =
      dartOrbitFace R (R.alpha (chart R geometry root root_face (f, j)))
    rw [← chart_mate, ← chart_mate, chart_face, chart_face]
    exact same
  by_contra different
  have adjacent : ∀ i j : Fin 3, i ≠ j → j = i + 1 ∨ i = j + 1 := by decide
  rcases adjacent i j different with next | previous
  · rw [next, side_rotate R geometry root root_face] at face
    exact opposite_consecutive_separate R geometry root root_face minimum _ face
  · rw [previous, side_rotate R geometry root root_face] at face
    exact opposite_consecutive_separate R geometry root root_face minimum _ face.symm

end
end FourColor.NativeTriangularCharts
