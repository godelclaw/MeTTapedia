import Mettapedia.Combinatorics.WitnessRigidity.PaletteChord

/-!
# A residual on two perpendicular directions
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Palette

open Lift

variable {I J : Type*} {q : Input I → F} {R : J → Input I → F} {v w p : Input I}

structure Axes (q : Input I → F) (v w : Input I) : Prop where
  vz : v.1 = 0
  wz : w.1 = 0
  va : sq q v ≠ 0
  wa : sq q w ≠ 0
  orth : polar q v w = 0

def Core (q : Input I → F) (v w p : Input I) :=
  Signs p.1 ∧ tilt q v p = 0 ∧ tilt q w p = 0

theorem Axes.swap (a : Axes q v w) : Axes q w v :=
  ⟨a.wz,a.vz,a.wa,a.va,(symmetric ..).trans a.orth⟩

theorem Core.swap (c : Core q v w p) : Core q w v p := ⟨c.1,c.2.2,c.2.1⟩

theorem Axes.move (a : Axes q v w) (h : Cut q R)
    (c : Core q v w p) (j : J) (t : F) :
    t * tilt (R j) w p + t^2 * sq (R j) w =
      -(sq q v * sq q w * sq (R j) v) * t^2 := by
  have g : tilt q v (p+t • w) = 0 := by
    rw [tilt_shift h.quad,c.2.1,a.orth]; ring
  have r := (h.chord (sign_shift c.1 a.wz t) a.vz a.va g j).1
  rw [tilt_line (h.row j),tilt_line h.quad,c.2.2,(h.chord c.1 a.vz a.va c.2.1 j).1] at r
  linear_combination r

theorem Axes.coeff (a : Axes q v w) (h : Cut q R) (c : Core q v w p) (j : J) :
    tilt (R j) w p = 0 ∧ sq (R j) w = -(sq q v * sq q w * sq (R j) v) := by
  have d := a.move h c j 1
  have e := a.move h c j (-1)
  have f : tilt (R j) w p = 0 := by linear_combination e - d + triple (tilt (R j) w p)
  rw [f] at d
  exact ⟨f,by simpa using d⟩

theorem Axes.mixed (a : Axes q v w) (h : Cut q R) (c : Core q v w p) (j : J)
    (n : polar (R j) v w ≠ 0) : q p + sq q w + sq q v = 0 := by
  have g : tilt q v (p+w) = 0 := by rw [tilt_move h.quad,c.2.1,a.orth,add_zero]
  have s : Signs (p+w).1 := by simpa using sign_shift c.1 a.wz 1
  by_contra x
  apply n
  have t := (h.chord s a.vz a.va g j).2 (by
    rw [tilt_add (f := q) p w,c.2.2,add_zero]; exact x)
  rwa [tilt_move (h.row j),(a.swap.coeff h c.swap j).1,zero_add] at t

theorem Axes.pure (a : Axes q v w) (h : Cut q R) (c : Core q v w p) (j : J)
    (n : sq (R j) v ≠ 0) :
    1 + sq q v * sq q w + (sq q v + sq q v) * q p = 0 := by
  have r := (h.chord c.1 a.vz a.va c.2.1 j).1
  rw [(h.chord c.1 a.wz a.wa c.2.2 j).1,(a.coeff h c j).2] at r
  apply (mul_eq_zero.mp (show _ * sq (R j) v = 0 from ?_)).resolve_right n
  linear_combination r - sq q v * q p * sq (R j) v * sign_square a.wa

theorem Axes.constant (a : Axes q v w) (h : Cut q R) {s : Input I}
    (c : Core q v w p) (d : Core q v w s) (ne : q p ≠ q s) (j : J) :
    sq (R j) v = 0 ∧ polar (R j) v w = 0 := by
  constructor
  · by_contra n
    apply ne
    apply mul_left_cancel₀ (show sq q v + sq q v ≠ 0 by rw [twice]; exact neg_ne_zero.mpr a.va)
    linear_combination a.pure h c j n - a.pure h d j n
  · by_contra n
    apply ne
    linear_combination a.mixed h c j n - a.mixed h d j n

end Palette
end Mettapedia.Combinatorics.WitnessRigidity
