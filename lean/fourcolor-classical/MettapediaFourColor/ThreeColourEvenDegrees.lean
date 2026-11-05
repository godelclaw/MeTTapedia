import MettapediaFourColor.TriangleColourPropagation

/-!
# A proper three-colouring forces even degrees in a triangular rotation

Consecutive neighbours have distinct colours and avoid the hub's colour.
Their two colours therefore alternate around the actual vertex cycle.
Parallel edge identities and cyclic geometry are retained.
-/
namespace FourColor.ThreeColourEvenDegrees
open Mettapedia.GraphTheory.FourColor EulerianSphere EulerianDartGeometry
open GoertzelV24FaceDualConnectedness Equiv Equiv.Perm
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geometry : Geometry R)

include geometry

theorem consecutive (d : R.D) : (rotationPrimalGraph R).Adj
    (R.vertOf (R.alpha d)) (R.vertOf (R.alpha (R.rho d))) := by
  have tri := triangular R geometry (R.alpha d)
  have first : R.phi (R.alpha d) = R.rho d := by
    simp [RotationSystem.phi_apply,R.alpha_involutive]
  rw [first] at tri
  have source := congrArg R.vertOf tri
  rw [R.vert_phi_eq_vert_alpha] at source
  have edge : (rotationPrimalGraph R).Adj
      (R.vertOf (R.alpha (R.rho d))) (R.vertOf (R.alpha d)) :=
    ⟨R.phi (R.rho d), R.vert_phi_eq_vert_alpha _, source⟩
  exact edge.symm

variable (C : (rotationPrimalGraph R).Coloring (Fin 3))

theorem two_step (d : R.D) :
    C (R.vertOf (R.alpha (R.rho (R.rho d)))) = C (R.vertOf (R.alpha d)) := by
  apply TriangleColourPropagation.third_unique
    (C (R.vertOf d)) (C (R.vertOf (R.alpha (R.rho d))))
  · exact C.valid ⟨R.rho d, R.vert_rho _, rfl⟩
  · exact (C.valid ⟨R.rho (R.rho d), (R.vert_rho _).trans (R.vert_rho d), rfl⟩).symm
  · exact (C.valid (consecutive R geometry (R.rho d))).symm
  · exact (C.valid ⟨d, rfl, rfl⟩).symm
  · exact C.valid (consecutive R geometry d)

theorem along_cycle (d : R.D) (n : ℕ) :
    C (R.vertOf (R.alpha ((R.rho ^ n) d))) =
      if n % 2 = 0 then C (R.vertOf (R.alpha d))
      else C (R.vertOf (R.alpha (R.rho d))) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih _ =>
    rw [show R.rho ^ (n+2) = R.rho * (R.rho * R.rho ^ n) by group]
    simp only [Perm.mul_apply,two_step R geometry C]
    simpa [Nat.add_mod] using ih

include C in
theorem even : EvenDegrees R := by
  intro v
  obtain ⟨d,rfl⟩ := vertex_surjective R geometry v
  have cycle := along_cycle R geometry C d (degree R (R.vertOf d))
  rw [vertex_period R geometry] at cycle
  apply Nat.even_iff.mpr
  by_contra odd
  rw [if_neg odd] at cycle
  exact C.valid (consecutive R geometry d) cycle

end
end FourColor.ThreeColourEvenDegrees
