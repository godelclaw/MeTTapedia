import Mettapedia.Combinatorics.WitnessRigidity.PaletteTransverse

/-!
# Centering the scalar reading on a vertical line
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Palette

open Lift

variable {I J : Type*} {q : Input I → F} {R : J → Input I → F}

theorem sign_square {a : F} (n : a ≠ 0) : a^2 = 1 :=
  (show ∀ x : F, x ≠ 0 → x^2 = 1 by decide) a n

def center (q : Input I → F) (v p : Input I) := p + (sq q v * tilt q v p) • v

theorem centered (h : Quadratic q) {v : Input I} (n : sq q v ≠ 0) (p : Input I) :
    tilt q v (center q v p) = 0 := by
  rw [center,tilt_shift h,show polar q v v = -sq q v by simp [sq]]
  linear_combination -(tilt q v p) * sign_square n

theorem centered_signs {p v : Input I} (s : Signs p.1) (z : v.1 = 0) :
    Signs (center q v p).1 := by simpa [center,z] using s

theorem sign_shift {p v : Input I} (s : Signs p.1) (z : v.1 = 0) (t : F) :
    Signs (p+t • v).1 := by simpa [z] using s

theorem center_step (h : Quadratic q) {v u : Input I} (p : Input I)
    (e : polar q v u = 0) : center q v (p+u) = center q v p + u := by
  rw [center,tilt_move h,e,add_zero,center,add_right_comm]

theorem center_back (q : Input I → F) (v p : Input I) :
    ∃ t : F, p = center q v p + t • v :=
  ⟨-(sq q v * tilt q v p),by simp [center,add_assoc]⟩

theorem Cut.chord (h : Cut q R) {p v : Input I} (s : Signs p.1) (z : v.1 = 0)
    (a : sq q v ≠ 0) (e : tilt q v p = 0) (j : J) :
    R j p = -(1 + sq q v * q p) * sq (R j) v ∧
    (q p + sq q v ≠ 0 → tilt (R j) v p = 0) := by
  have ends (t : F) (n : t ≠ 0) (k : q p + sq q v ≠ 0) :
      R j p + t * tilt (R j) v p + t^2 * sq (R j) v = 0 := by
    rw [← tilt_line (h.row j)]
    apply h.agree _ (signs_valid (sign_shift s z t) _) _ j
    simpa [tilt_line h.quad p v t,e,sign_square n] using k
  by_cases k : q p + sq q v = 0
  · have l := eq_neg_of_add_eq_zero_left k
    have n : q p ≠ 0 := by rw [l]; exact neg_ne_zero.mpr a
    refine ⟨?_,fun b => (b k).elim⟩
    rw [h.agree _ (signs_valid s _) n j,l,mul_neg,← pow_two,sign_square a]
    simp
  have b := ends 1 one_ne_zero k
  have c := ends (-1) (neg_ne_zero.mpr one_ne_zero) k
  have d : tilt (R j) v p = 0 := by
    linear_combination c - b + triple (tilt (R j) v p)
  refine ⟨?_,fun _ => d⟩
  have w : R j p = -sq (R j) v := by rw [d] at b; linear_combination b
  rw [w]
  by_cases g : q p = 0
  · simp [g]
  have r := h.agree _ (signs_valid s _) g j
  rw [w,neg_eq_zero] at r
  simp [r]

end Palette
end Mettapedia.Combinatorics.WitnessRigidity
