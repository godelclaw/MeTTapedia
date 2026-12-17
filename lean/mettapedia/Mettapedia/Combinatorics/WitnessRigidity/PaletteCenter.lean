import Mettapedia.Combinatorics.WitnessRigidity.PaletteStep

/-!
# Scalar values at the centers of parallel lines
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Palette

open Lift

section Maps

variable {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] {f : Y → Z}
    {g : X → Y}

theorem quad_pre (h : Quadratic f) (a : ∀ u v, g (u+v) = g u + g v - g 0) :
    Quadratic (fun x => f (g x)) := by
  let d (u : X) := g u - g 0
  have add (u v) : d (u+v) = d u + d v := by
    unfold d
    rw [a]
    abel
  have t (u v) : polar (fun x => f (g x)) u v = polar f (d u) (d v) := by
    have e : g (u+v) = g 0 + d u + d v := by unfold d; rw [a]; abel
    have m := h (d v) (g 0) (d u)
    rw [symmetric (d v) (_+_),symmetric (d v) (g 0),symmetric (d v) (d u)] at m
    simp only [polar] at m ⊢
    rw [e]
    have eq (z : X) : g 0 + d z = g z := by unfold d; abel
    rw [eq u,eq v] at m
    rw [eq u]
    linear_combination (norm := abel) m
  intro u v w
  rw [t,t,t,add,h]

end Maps

variable {I J : Type*} {q : Input I → F} {R : J → Input I → F} {v w p : Input I}

theorem tilt_sum (h : Quadratic q) (v a b : Input I) :
    tilt q v (a+b) = tilt q v a + tilt q v b - tilt q v 0 := by
  simp only [tilt,h v]
  have z : polar q v 0 = 0 := by simp [polar]
  rw [z]
  ring

theorem quad_center (h : Quadratic q) (v : Input I) :
    Quadratic (fun p => q (center q v p)) := by
  apply quad_pre h
  intro a b
  simp only [center,tilt_sum h,mul_sub,mul_add,add_smul,sub_smul]
  abel

theorem forced_value (b d u t : F) (n : b ≠ 0)
    (a : ∀ z : F, d+z*t ≠ 0 → u+z*b = 0) : d = 0 := by
  by_contra v
  have e := a 0 (by simpa using v)
  simp only [zero_mul,add_zero] at e
  have k : d + 1*t = 0 := by
    by_contra r
    have g := a 1 r
    rw [e,zero_add,one_mul] at g
    contradiction
  have r : d + (-1)*t = 0 := by
    by_contra g
    have f := a (-1) g
    rw [e,zero_add,neg_one_mul,neg_eq_zero] at f
    contradiction
  apply v
  linear_combination triple d - k - r

theorem Cut.constant_center (h : Cut q R)
    (z : v.1 = 0) (a : sq q v ≠ 0) (d : w.1 = 0)
    (e : polar q v w = 0) (f : sq q w = 0) (j : J) (n : polar (R j) v w ≠ 0)
    (s : Signs p.1) : q (center q v p) = -sq q v := by
  let x := center q v p
  apply eq_neg_of_add_eq_zero_left
  apply forced_value _ _ (tilt (R j) v x) (tilt q w x) n
  intro t b
  have g : tilt q v (x+t • w) = 0 := by
    rw [tilt_shift h.quad,e,mul_zero,add_zero]; exact centered h.quad a p
  have r : q (x+t • w) + sq q v ≠ 0 := by
    rw [tilt_line h.quad,f,mul_zero,add_zero,add_right_comm]
    exact b
  rw [← tilt_shift (h.row j)]
  exact (h.chord (sign_shift (centered_signs s z) d t) z a g j).2 r

end Palette
end Mettapedia.Combinatorics.WitnessRigidity
