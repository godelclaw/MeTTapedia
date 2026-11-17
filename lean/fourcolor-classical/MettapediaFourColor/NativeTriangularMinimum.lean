import MettapediaFourColor.EulerianDartGeometry

/-!
# Every loopless native triangular sphere has minimum degree two

A one-valent vertex would make the remaining edge of its incident
triangle a loop. The argument keeps actual native darts and does not
require even degrees or a simple underlying graph.
-/
namespace FourColor.NativeTriangularMinimum

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianDartGeometry

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geometry : Geometry R)

include geometry

theorem not_one (d : R.D) : degree R (R.vertOf d) ≠ 1 := by
  intro one
  have period := vertex_period R geometry d
  rw [one,pow_one] at period
  have step : R.phi (R.alpha d) = d := by
    change R.rho (R.alpha (R.alpha d)) = d
    rw [R.alpha_involutive]
    exact period
  have triangle := triangular R geometry (R.alpha d)
  rw [step] at triangle
  have target : R.vertOf (R.alpha (R.phi d)) = R.vertOf (R.alpha d) :=
    (R.vert_phi_eq_vert_alpha (R.phi d)).symm.trans (congrArg R.vertOf triangle)
  exact R.no_self_loops (R.phi d) ((R.vert_phi_eq_vert_alpha d).trans target.symm)

theorem minimum_two : ∀ v, 2 ≤ degree R v := by
  intro v
  have positive := EulerianSphere.degree_positive R geometry v
  obtain ⟨d,source⟩ := EulerianSphere.vertex_surjective R geometry v
  have notOne := not_one R geometry d
  rw [source] at notOne
  omega

end
end FourColor.NativeTriangularMinimum
