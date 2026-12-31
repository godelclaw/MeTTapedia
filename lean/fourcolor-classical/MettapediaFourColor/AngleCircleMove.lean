import MettapediaFourColor.AngleCircleJoint

/-!
# Turning a ring and reading the four entries shared across an edge
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Port Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Station Ternary EvenWheelBoundaryReading
set_option backward.isDefEq.respectTransparency false

variable {x : Halo}

theorem first_mark (g : Good x) : firstAt (mark x) = encode (x.2 0) := by
  have := (regular (centre g).here).lower
  rw [firstAt,body_mark g,show x.1.1 = (x.1.1-1)+1 by omega,stack,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (bounded (here g 0))]

theorem second_mark (g : Good x) : secondAt (mark x) = encode (x.2 1) := by
  have := (regular (centre g).here).lower
  rw [secondAt,body_mark g,show x.1.1 = (x.1.1-2)+1+1 by omega,stack,
    Nat.add_mul_div_left _ _ (by decide : 0 < radix),Nat.div_eq_of_lt (bounded (here g 0)),
    zero_add,stack,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (bounded (here g 1))]

theorem ahead_mark (g : Good x) : ahead (mark x) = mark (spin turnWord x) := by
  let d := x.1.1 - 1
  have := (regular (centre g).here).lower
  have e : x.1.1 = d+1 := by unfold d;omega
  have a : x.2 ((d:ℤ)+1) = x.2 0 :=
    (congrArg x.2 (show (d:ℤ)+1 = 0 + (x.1.1 : ℤ) by omega)).trans (g.2 0)
  rw [ahead,top_mark g,body_mark g,width_mark g,first_mark g,next_code (regular (centre g).here)]
  change _ = encode (turnWord x.1) + radix * stack (fun i => x.2 (i+1)) x.1.1
  rw [e,Nat.add_sub_cancel,stack_extra (fun i => x.2 (i+1)) d,
    stack,Nat.add_mul_div_left _ _ (by decide : 0 < radix),
    Nat.div_eq_of_lt (bounded (here g 0)),zero_add,a]

theorem behind_mark (g : Good x) :
    behind (mark x) = mark ((spin turnWord).symm x) := by
  have := (regular (centre g).here).lower
  rw [behind,(last_data g).1,(last_data g).2,top_mark g,prev_code (regular (centre g).here)]
  change _ = encode (turnWord.symm x.1) + radix * stack (fun i => x.2 (i-1)) x.1.1
  rw [show x.1.1 = (x.1.1-1)+1 by omega,Nat.add_sub_cancel,stack]
  simp

def offset (x : Halo) (j : ℤ) : Halo := ((turnWord ^ j) x.1,fun i => x.2 (i+j))

theorem Good.move (g : Good x) (j : ℤ) : Good (offset x j) := by
  constructor
  · intro i
    dsimp only [offset]
    rw [← Equiv.Perm.mul_apply,← zpow_add,add_right_comm i 1 j]
    exact g.1 (i+j)
  · intro i
    change x.2 (i+((((turnWord ^ j) x.1).1):ℤ)+j) = x.2 (i+j)
    rw [advance,add_right_comm]
    exact g.2 (i+j)

theorem offset_apply (x : Halo) (i j : ℤ) : offset (offset x i) j = offset x (j+i) := by
  simp only [offset,zpow_add,Equiv.Perm.mul_apply,add_assoc]

@[simp] theorem offset_id (x : Halo) : offset x 0 = x := by simp [offset]

theorem offset_one (x : Halo) : offset x 1 = spin turnWord x := by
  rw [offset,zpow_one]
  rfl

end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
