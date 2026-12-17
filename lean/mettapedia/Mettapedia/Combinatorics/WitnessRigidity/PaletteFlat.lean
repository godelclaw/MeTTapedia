import Mettapedia.Combinatorics.WitnessRigidity.PaletteGap

/-!
# An affine vertical reading on the sign slices
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Palette

open Lift

variable {I J : Type*} {q : Input I → F} {R : J → Input I → F} {v w p : Input I}

def Straight (q : Input I → F) := ∀ v : Input I, v.1 = 0 → sq q v = 0

def rowMap (h : Quadratic q) (p : Input I) : Vec I →ₗ[F] F :=
  ((axis h).comp rise) + tint h p

theorem row_apply (h : Quadratic q) (p : Input I) (w : Vec I) :
    rowMap h p w = tilt q (rise w) p := by
  change tilt q (rise w) 0 + polar q p (rise w) = _
  rw [tilt,tilt,symmetric p (rise w),show polar q (rise w) 0 = 0 by simp [polar]]
  ring

theorem Straight.flat (b : Straight q) (h : Quadratic q)
    (z : v.1 = 0) (d : w.1 = 0) : polar q v w = 0 := by
  have t := b (v+w) (by simp [z,d])
  simpa [sq_add h,b v z,b w d] using t

theorem Cut.flat_value (h : Cut q R) (b : Straight q) (s : Signs p.1)
    (z : v.1 = 0) (a : tilt q v p ≠ 0) (j : J) :
    R j p = (q p ^ 2 - 1) * sq (R j) v := by
  by_cases e : q p = 0
  · have g (t : F) (n : t ≠ 0) : R j (p+t • v) = 0 := by
      apply h.agree _ (signs_valid (sign_shift s z t) _) _ j
      rw [tilt_line h.quad,b v z,e,mul_zero,zero_add,add_zero]
      exact mul_ne_zero n a
    have d := line_sum (h.row j) p v
    rw [show R j (p+v) = 0 by simpa using g 1 one_ne_zero,
      show R j (p-v) = 0 by simpa [sub_eq_add_neg] using g (-1) (by decide),add_zero,add_zero] at d
    rw [d,e,sq]
    ring
  rw [h.agree _ (signs_valid s _) e j,sign_square e]
  ring

theorem Cut.flat_square (h : Cut q R) (b : Straight q) (s : Signs p.1)
    (z : v.1 = 0) (a : tilt q v p ≠ 0) (d : w.1 = 0) (j : J) :
    sq (R j) w = tilt q w p ^ 2 * sq (R j) v := by
  have f (t : F) :
      R j (p+t • w) = ((q p + t*tilt q w p)^2-1) * sq (R j) v := by
    have g : tilt q v (p+t • w) ≠ 0 := by
      rwa [tilt_shift h.quad,b.flat h.quad z d,mul_zero,add_zero]
    rw [h.flat_value b (sign_shift s d t) z g j,tilt_line h.quad,b w d,mul_zero,add_zero]
  have u := f 1
  have t := f (-1)
  rw [tilt_line (h.row j),h.flat_value b s z a j] at u t
  linear_combination -u - t + triple (sq (R j) w) - (tilt q w p)^2 * triple (sq (R j) v)

theorem Cut.flat_move (h : Cut q R) (b : Straight q) (s : Signs p.1)
    (z : v.1 = 0) (a : tilt q v p ≠ 0) (d : w.1 = 0)
    (same : tilt q w p = 0 ∨ ∀ j, sq (R j) v = 0) (j : J) :
    R j (p+w) = R j p := by
  have u : Signs (p+w).1 := by simpa [d] using s
  have g : tilt q v (p+w) ≠ 0 := by rwa [tilt_move h.quad,b.flat h.quad z d,add_zero]
  rw [h.flat_value b u z g j,h.flat_value b s z a j]
  rcases same with k|k
  · rw [tilt_add (f := q) p w,b w d,k,add_zero,add_zero]
  rw [k,mul_zero,mul_zero]

end Palette
end Mettapedia.Combinatorics.WitnessRigidity
