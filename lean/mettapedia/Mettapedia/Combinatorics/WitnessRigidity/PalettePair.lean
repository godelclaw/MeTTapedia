import Mettapedia.Combinatorics.WitnessRigidity.PaletteFlat

/-!
# Two sign slices with at most one common sign
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Palette

open Lift

variable {I J : Type*} {q : Input I → F} {R : J → Input I → F} {v : Input I}

theorem tilt_pair [Fintype I] (m : 3 ≤ Fintype.card I) (h : Quadratic q) {x : Vec I}
    (s : Signs x) (a : tilt q v (x,0) ≠ 0) :
    ∃ (y : Vec I) (i : I), Signs y ∧ tilt q v (y,0) ≠ 0 ∧ ∀ j, j ≠ i → x j + y j = 0 := by
  classical
  by_cases t : tilt q v (-x,0) ≠ 0
  · have u : Nonempty I := Fintype.card_pos_iff.mp (by omega)
    exact ⟨-x,Classical.choice u,fun j => neg_ne_zero.mpr (s j),t,by simp⟩
  push Not at t
  let d (i : I) : Input I := (Pi.single i (x i),0)
  have f : ∃ i, polar q v (d i) ≠ 0 := by
    by_contra! e
    have g : (∑ i, d i) = (x,0) := by
      ext j <;> simp [d,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]
    have k : polar q v (x,0) = 0 := by
      rw [← g]
      change h.lin v _ = 0
      rw [map_sum]
      exact sum_eq_zero fun i _ => e i
    have l := tilt_move h (-x,0) v (x,0)
    rw [k,t] at l
    have p : tilt q v 0 = 0 := by simpa [Prod.mk_add_mk,← Prod.mk_zero_zero] using l
    apply a
    simpa [p,k] using tilt_move h 0 v (x,0)
  obtain ⟨i,k⟩ := f
  refine ⟨-x-Pi.single i (x i),i,?_,?_,?_⟩
  · intro j
    by_cases b : j = i
    · subst j
      simp only [Pi.sub_apply,Pi.neg_apply,Pi.single_eq_same,sub_eq_add_neg,twice,neg_neg]
      exact s i
    simp [b,s j]
  · have g := tilt_move h (-x,0) v (-(d i))
    rw [h.neg,t,zero_add] at g
    apply ne_of_eq_of_ne _ (neg_ne_zero.mpr k)
    simpa [d,Prod.mk_add_mk,sub_eq_add_neg] using g
  · intro j b
    simp [b]

theorem Cut.common_dir [Fintype I] (m : 3 ≤ Fintype.card I) (h : Cut q R)
    (b : Straight q) (z : v.1 = 0) {p r : Input I}
    (s : Signs p.1) (t : Signs r.1) (a : tilt q v p ≠ 0) (c : tilt q v r ≠ 0) (i : I) :
    ∃ w : Vec I, w ≠ 0 ∧ w i = 0 ∧ tilt q (rise w) (-(p+r)) = 0 ∧
      ∀ j, R j (p+rise w) = R j p ∧ R j (r+rise w) = R j r := by
  by_cases k : ∀ j, sq (R j) v = 0
  · obtain ⟨w,n,g,f⟩ := transverse m (LinearMap.proj i) (rowMap h.quad (-(p+r)))
    rw [row_apply] at f
    exact ⟨w,n,g,f,fun j => ⟨h.flat_move b s z a rfl (.inr k) j,
      h.flat_move b t z c rfl (.inr k) j⟩⟩
  push Not at k
  obtain ⟨j,l⟩ := k
  obtain ⟨w,n,g,f⟩ := transverse m (LinearMap.proj i) (rowMap h.quad p)
  rw [row_apply] at f
  have y : tilt q (rise w) r = 0 := by
    have u := h.flat_square b s z a (w := rise w) rfl j
    rw [f,h.flat_square b t z c rfl j] at u
    simpa using mul_right_cancel₀ l u
  refine ⟨w,n,g,by rw [tilt_affine h.quad,f,y,add_zero,neg_zero],fun j => ?_⟩
  exact ⟨h.flat_move b s z a rfl (.inl f) j,h.flat_move b t z c rfl (.inl y) j⟩

end Palette
end Mettapedia.Combinatorics.WitnessRigidity
