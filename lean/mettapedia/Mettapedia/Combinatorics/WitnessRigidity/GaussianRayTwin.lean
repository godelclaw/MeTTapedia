import Mettapedia.Combinatorics.WitnessRigidity.GaussianRayRepeat

/-!
# Two equal leading coefficients force two decompositions with positive shifts
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianRay
open AddMonoidAlgebra Complex PhaseChoice GaussianTerm GaussianStar Finset
open scoped Classical

variable {F : Frame} {y z : Row} {i j k : Idx} {S : Finset Row}

variable {s t u v : Term}

theorem shift_pos (h : Shift F i k j s t) :
    (base F k).im - (base F i).im = (F.C.coeff 0).re * s.phase.im ∨
    (base F k).im - (base F i).im =
      ((F.C.coeff 0).re + (base F j).re) * s.phase.im := by
  have a := congrArg Complex.im (shift_constant h)
  have e : s.phase.re = 0 := by rcases h.phase with e | e <;> simp [e]
  rcases h.next with l | l
  · right
    rw [l,initial,ite_eq_left h.deg] at a
    simpa [mul_im,e,add_mul] using a
  left
  rw [initial,ite_eq_right l.ne'] at a
  simpa [mul_im,e] using a

theorem same_sign (h : Shift F i k j s u) (l : Shift F j k i t v)
    (e : base F i = base F j) : s = t := by
  refine (unique_phase h.deg l.deg h.phase l.phase).resolve_right ?_
  intro n
  have a := shift_pos h
  have b := shift_pos l
  rw [e,n,Term.phase_neg] at a
  have p := F.center.start.1
  have q : 0 < (base F i).re := (F.side i).start.1
  have r : 0 < (base F j).re := (F.side j).start.1
  rcases l.phase with w | w <;> simp [w] at a b <;>
    rcases a with a | a <;> rcases b with b | b <;> linarith

theorem large_shift (h : Shift F i k j s u) (l : Shift F j k i s v)
    (e : base F i = base F j) (ne : F.A i ≠ F.A j) : 0 < u.deg := by
  refine h.next.resolve_left ?_
  intro eq
  have a := shift_constant h
  have b := shift_constant l
  rw [eq,initial,ite_eq_left h.deg,e] at a
  rcases l.next with z | z
  · have m := h.eq
    have n := l.eq
    rw [eq] at m
    rw [z] at n
    have q : (F.A i-F.A j)*(s.pol-1) = 0 := by linear_combination m - n
    have w : s = 1 := Term.injective (by
      rw [Term.pol_one]
      exact sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_left (sub_ne_zero.mpr ne)))
    have p := h.phase
    rw [w,Term.phase_one] at p
    rcases p with p | p <;> have t := congrArg Complex.re p <;> norm_num at t
  rw [initial,ite_eq_right z.ne',mul_zero,add_zero] at b
  rw [b] at a
  exact mul_ne_zero (F.side j).head s.nz (left_eq_add.mp a)

theorem twins (f : Full F S) (h : Tri i j k) (e : base F i = base F j)
    (n : base F i ≠ base F k) :
    ∃ s u v : Term, s.deg = 0 ∧ 0 < u.deg ∧ 0 < v.deg ∧
      F.A k - F.C*s.pol = F.A i + F.A j*u.pol ∧
      F.A k - F.C*s.pol = F.A j + F.A i*v.pol := by
  obtain ⟨s,u,p⟩ := shift f h.next.next.swap n
  obtain ⟨t,v,q⟩ := shift f h.next (Ne.symm (n.symm.trans_eq e))
  obtain rfl := same_sign p q e
  have ne := f.distinct.1.ne h.1
  exact ⟨_,u,v,p.deg,large_shift p q e ne,large_shift q p e.symm ne.symm,
    by linear_combination p.eq,by linear_combination q.eq⟩

end Mettapedia.Combinatorics.WitnessRigidity.GaussianRay
