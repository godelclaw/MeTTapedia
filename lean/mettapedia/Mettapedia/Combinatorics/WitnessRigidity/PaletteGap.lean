import Mettapedia.Combinatorics.WitnessRigidity.PaletteCenter

/-!
# With one active axis the scalar reading omits one value
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Palette

open Lift

variable {I J : Type*} {q : Input I → F} {R : J → Input I → F} {v w p : Input I}

theorem center_value (h : Quadratic q) {v : Input I} (a : sq q v ≠ 0) (p : Input I) :
    q (center q v p) = q p - sq q v * tilt q v p ^ 2 := by
  rw [center,tilt_line h]
  linear_combination sq q v * (tilt q v p)^2 * sign_square a +
    sq q v * (tilt q v p)^2 * triple (1:F)

theorem one_axis (h : Quadratic q) {v w : Input I} (a : sq q v ≠ 0)
    (base : ∀ p : Input I, Signs p.1 → q (center q v p) = -sq q v)
    (d : w.1 = 0) (e : polar q v w = 0) (p : Input I) :
    q (p+w) = q p := by
  apply shift_extend h
  intro u s
  have t := (base (u+w) (by simpa [d] using s)).trans (base u s).symm
  rw [center_value h a,center_value h a,tilt_move h,e,add_zero] at t
  exact sub_left_inj.mp t

theorem single_gap (h : Quadratic q) (e : tilt q v 0 ≠ 0)
    (i : I) : ∃ x, OpenAt i x ∧ tilt q v (x,0) ≠ 0 := by
  classical
  let x (j : I) : F := if j = i then 0 else 1
  have a : OpenAt i x := ⟨by simp [x],fun j k => by simp [x,k]⟩
  by_cases k : tilt q v (x,0) ≠ 0
  · exact ⟨x,a,k⟩
  push Not at k
  refine ⟨-x,⟨by simp [a.1],fun j b => neg_ne_zero.mpr (a.2 j b)⟩,?_⟩
  intro n
  have g := tilt_affine h v (x,0) (-x,0)
  rw [k,n] at g
  apply e
  simpa [Prod.mk_add_mk,← Prod.mk_zero_zero] using g

theorem Cut.one_gap [Fintype I] (m : 3 ≤ Fintype.card I) (h : Cut q R)
    (z : v.1 = 0) (a : sq q v ≠ 0) (u : tilt q v 0 ≠ 0)
    (base : ∀ p : Input I, Signs p.1 → q (center q v p) = -sq q v) (i : I) :
    ∃ p : Input I, OpenAt i p.1 ∧ q (center q v p) = -sq q v := by
  obtain ⟨x,g,k⟩ := single_gap h.quad u i
  obtain ⟨w,n,e,t⟩ := transverse m (tint h.quad v) (LinearMap.proj i)
  have f := one_axis h.quad a base (w := rise w) rfl e
  obtain ⟨_,j,b⟩ := h.visible z a w n e (by simpa using (f 0).symm)
  have l : Valid x w := by
    intro r r0
    by_cases c : r = i
    · subst r; exact t
    exact (g.2 r c r0).elim
  have y : q (x,0) = 0 := by
    by_contra r
    have d := h.step z a (w := rise w) rfl e j (x,0)
    have y : Valid ((x,0)+rise w).1 ((x,0)+rise w).2 := by simpa [rise] using l
    rw [h.agree _ y (by rwa [f]) j,h.agree _ (fun _ _ => rfl) r j,f] at d
    exact mul_ne_zero (mul_ne_zero a k) b (by simpa using d)
  exact ⟨(x,0),g,by rw [center_value h.quad a,y,sign_square k,mul_one,zero_sub]⟩

theorem Cut.omits [Fintype I] (m : 3 ≤ Fintype.card I) (h : Cut q R)
    (z : v.1 = 0) (a : sq q v ≠ 0) :
    ∀ p : Input I, q p = 0 ∨ q p = -sq q v := by
  obtain ⟨w,n,e,t⟩ := transverse m (tint h.quad v) ((axis h.quad).comp rise)
  have f : sq q (rise w) = 0 := by
    by_contra b
    exact Axes.impossible m ⟨z,rfl,a,b,e⟩ h
  have g : tilt q (rise w) 0 = 0 := t
  obtain ⟨u,j,b⟩ := h.visible z a w n e (by simpa [f,g] using (tilt_add (f := q) 0 (rise w)).symm)
  have base : ∀ p : Input I, Signs p.1 → q (center q v p) = -sq q v :=
    fun _ s => h.constant_center z a rfl e f j b s
  intro p
  have k := fill (quad_center h.quad v) _ base (h.one_gap m z a u base) p
  change q (center q v p) = _ at k
  rw [center_value h.quad a] at k
  by_cases d : tilt q v p = 0
  · right; simpa [d] using k
  left
  rw [sign_square d,mul_one] at k
  linear_combination k

end Palette
end Mettapedia.Combinatorics.WitnessRigidity
