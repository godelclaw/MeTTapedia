import Mettapedia.Combinatorics.WitnessRigidity.PalettePlane

/-!
# Transport of differences transverse to one active direction
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Palette

open Lift

variable {I J : Type*} {q : Input I → F} {R : J → Input I → F} {v w p : Input I}

theorem tilt_affine (h : Quadratic q) (v a b : Input I) :
    tilt q v (-(a+b)) = -(tilt q v a + tilt q v b) := by
  simp only [tilt,h.neg,h v]
  linear_combination triple (q v) - triple (q 0) - triple (sq q v)

theorem diff_affine (h : Quadratic q) (v a b : Input I) :
    q (-(a+b)+v) - q (-(a+b)) = -((q (a+v)-q a)+(q (b+v)-q b)) := by
  rw [tilt_add (f := q) (-(a+b)) v,tilt_add (f := q) a v,tilt_add (f := q) b v,
    tilt_affine h]
  linear_combination triple (sq q v)

theorem center_diff {f : Input I → F} (h : Quadratic f) (q : Input I → F)
    (v w p : Input I) : f (center q v p+w) - f (center q v p) =
      f (p+w) - f p + sq q v * tilt q v p * polar f v w := by
  rw [center,move_value h,trit_scale (h w),smul_eq_mul,symmetric w v]

theorem Cut.step (h : Cut q R) (z : v.1 = 0) (a : sq q v ≠ 0)
    (d : w.1 = 0) (e : polar q v w = 0) (j : J) (p : Input I) :
    R j (p+w) - R j p + sq q v * tilt q v p * polar (R j) v w +
      sq q v * (q (p+w)-q p) * sq (R j) v = 0 := by
  refine affine_extend (fun u => R j (u+w) - R j u + sq q v * tilt q v u * polar (R j) v w +
    sq q v * (q (u+w)-q u) * sq (R j) v) ?_ ?_ p
  · intro x y
    rw [diff_affine (h.row j),tilt_affine h.quad,diff_affine h.quad]
    ring
  intro u s
  have b := centered_signs (q := q) s z
  have c := centered h.quad a u
  have t := (h.chord b z a c j).1
  have k := (h.chord (p := center q v u + w) (by simpa [d] using b)
    z a (by rw [tilt_move h.quad,c,e,add_zero]) j).1
  have g : q (center q v u+w) - q (center q v u) = q (u+w) - q u := by
    rw [center_diff h.quad,e,mul_zero,add_zero]
  rw [← center_diff (h.row j),← g,t,k]
  ring

theorem Cut.visible (h : Cut q R)
    (z : v.1 = 0) (a : sq q v ≠ 0) (w : Vec I) (n : w ≠ 0)
    (e : polar q v (rise w) = 0) (k : q 0 = q (rise w)) :
    tilt q v 0 ≠ 0 ∧ ∃ j, polar (R j) v (rise w) ≠ 0 := by
  by_contra g
  apply n
  apply h.at_origin k
  intro j
  have u := h.step z a (w := rise w) rfl e j 0
  rw [zero_add,← k,sub_self,mul_zero,zero_mul,add_zero] at u
  have b : tilt q v 0 = 0 ∨ polar (R j) v (rise w) = 0 := by
    by_cases b : tilt q v 0 = 0
    · exact .inl b
    exact .inr (by by_contra t; exact g ⟨b,j,t⟩)
  symm
  rcases b with b|b <;> rw [b] at u <;> simpa [sub_eq_zero] using u

end Palette
end Mettapedia.Combinatorics.WitnessRigidity
