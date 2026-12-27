import MettapediaFourColor.PairHoleStar
import MettapediaFourColor.NativeOffCoreFourDegree

/-!
# Degree accounting for two degree-three ears

In the cone both endpoints have degree four. The flip increases
the first endpoint by one and leaves the other fixed. The following
fold subtracts four from their sum, giving a degree-five vertex.
At the other increased corner the fold removes two incidences.
-/
namespace FourColor.PairHoleStar

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere TriangularFlip

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (d : R.D) (geometry : Geometry R)
  (five : degree R (R.vertOf d) = 5) (simple : SimpleAt R (R.vertOf d))

local notation "F" => flipped R d geometry five simple
local notation "x" => nextDart R d geometry five simple
local notation "h" => flip_sphere R d geometry five simple
local notation "four₀" => four R d geometry five simple
local notation "n" => neighbour R d
local notation "f" => EulerianFourStar.neighbour (F) (x)

include geometry five simple in
theorem fourth_corner : f 3 = corner R d 2 := by
  have third : (F).rho (spoke R d 3) = spoke R d 4 := by
    rw [hub_rotation R d geometry (corners R d geometry five simple) (spoke R d 3)
      (FanHoleStar.spoke_source R d 3) (spoke_ne_zero R d geometry five 3 (by decide)),
      FanHoleStar.rotate R d geometry five (Or.inl rfl)]
    exact ite_eq_right (spoke_ne_zero R d geometry five 4 (by decide))
  have powers : ((F).rho ^ 3) (spoke R d 1) = spoke R d 4 := by
    rw [pow_succ,pow_two,Perm.mul_apply,Perm.mul_apply,first_rotation,second_rotation,third]
  change (F).vertOf ((F).alpha (((F).rho ^ 3) (spoke R d 1))) = _
  rw [powers]
  have atFour : corner R d 2 = n 4 := congrArg R.vertOf
    (FanHoleStar.face_rim R d geometry five (Or.inl rfl) (0 : Fin 5))
  exact (hub_target R d geometry (corners R d geometry five simple) (spoke R d 4)
    (FanHoleStar.spoke_source R d 4) (spoke_ne_zero R d geometry five 4 (by decide))).trans
      atFour.symm

include geometry five simple in
theorem first_corner : f 0 = corner R d 3 := by
  rw [neighbour_zero]
  symm
  change R.vertOf (R.phi (R.phi (R.alpha d))) = R.vertOf (R.alpha ((R.rho ^ 1) d))
  have first : R.phi (R.alpha d) = R.rho d := by
    change R.rho (R.alpha (R.alpha d)) = R.rho d
    rw [R.alpha_involutive]
  rw [first,pow_one]
  exact face_source R (R.rho d)

theorem raised (v : V) :
    degree (F) v ≤ degree R v + (if f 3 = v then 1 else 0) +
      (if f 0 = v then 1 else 0) := by
  have account := degree_balance R d geometry (corners R d geometry five simple) v
  rw [first_corner,fourth_corner]
  exact le_trans (Nat.le_add_right _ _)
    ((Nat.le_add_right _ _).trans_eq account)

end
end FourColor.PairHoleStar
