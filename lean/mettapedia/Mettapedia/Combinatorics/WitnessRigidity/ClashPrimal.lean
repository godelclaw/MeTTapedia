import Mettapedia.Combinatorics.WitnessRigidity.ClashCoupled

/-!
# Primal collision counts control every witness shared with the first input
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

open Energy Palette
variable {Y Z I : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq Y] [Fintype Y]
  [Fintype I] [DecidableEq I] [Fintype Z] [AddCommGroup Z] [Module F Z]
  {P : Input I → Y} {T : Vec I × Z → Y}

def solutions (P : Input I → Y) (T : Vec I × Z → Y) :=
  ∑ a : I → Bool, hits (fun y => P (digits a,y)) (fun z => T (digits a,z))

omit [Fintype Y] [AddCommGroup Z] [Module F Z] in
theorem sum_joint [Fintype (Y →ₗ[F] F)] :
    (∑ f, joint P T f) =
      (2 * Fintype.card (Y →ₗ[F] F) : ℤ) * solutions P T := by
  unfold joint solutions
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun b _ => hits_formula (fun y => P (digits b,y)) (fun z => T (digits b,z))

theorem sum_left [Fintype (Y →ₗ[F] F)] :
    (∑ f, leftMass P f) = (2 * Fintype.card (Y →ₗ[F] F) : ℤ) *
      ((∑ d, overlap P id d : ℕ) : ℤ) := by
  have v : (∑ x, count (fun y => P (x,y))) = ((∑ d, overlap P id d : ℕ) : ℤ) := pairs P (fun x => x)
  unfold leftMass
  rw [sum_comm,← v,mul_sum]
  exact sum_congr rfl fun x _ => bridges (fun y => P (x,y))

omit [Fintype I] [DecidableEq I] [Module F Z] in
theorem sum_right [Fintype (Y →ₗ[F] F)] :
    (∑ f, rightMass T f) = (2 * Fintype.card (Y →ₗ[F] F) : ℤ) * count (pure T) :=
  bridges (pure T)

theorem primal (p : Quadratic P) (t : Quadratic T) :
    3^Fintype.card I * solutions P T ^ 2 ≤
      (4^Fintype.card I * ((∑ d, overlap P id d : ℕ) : ℤ)) * count (pure T) := by
  let := dual Y
  have v := together p t
  rw [sum_joint,sum_left,sum_right] at v
  let c := (2 * Fintype.card (Y →ₗ[F] F) : ℤ)
  have z : 0 < c := by
    have r := Fintype.card_pos (α := Y →ₗ[F] F)
    unfold c
    exact_mod_cast Nat.mul_pos (by decide : 0 < 2) r
  apply le_of_mul_le_mul_left _ (pow_pos z 2)
  exact (by ring : _ = 3^Fintype.card I * (c * solutions P T)^2).le.trans
    (v.trans_eq (by unfold c; ring))

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
