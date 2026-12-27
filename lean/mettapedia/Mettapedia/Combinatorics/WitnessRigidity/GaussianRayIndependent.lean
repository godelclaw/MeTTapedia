import Mettapedia.Combinatorics.WitnessRigidity.GaussianRayChange
import Mettapedia.Combinatorics.WitnessRigidity.GaussianTermBinomial

/-!
# A missed equal pair forbids proportionality of the complementary coefficients
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianRay
open AddMonoidAlgebra Complex PhaseChoice GaussianTerm GaussianStar Finset
open scoped Classical

variable {F : Frame} {y z : Row} {i j k : Idx} {S : Finset Row}

theorem independent (f : Full F S) (h : Tri i j k) (t : base F i = base F j)
    (r s : ℂ) (nz : r ≠ 0)
    (e : ∀ l, (F.A k).coeff l * r = F.C.coeff l * s) : False := by
  obtain ⟨y,p,g⟩ := f.gap k
  have a := f.ok _ p
  obtain ⟨d,m⟩ := g.high h a (g.strict h a t)
  have ns : s ≠ 0 := by
    intro b
    exact mul_ne_zero (F.side k).head nz ((e 0).trans (by rw [b,mul_zero]))
  have q : F.d k = F.D := by
    refine (F.high k).eq_or_lt.resolve_right ?_
    intro l
    exact mul_ne_zero F.center.top ns ((e F.D).symm.trans (by
      rw [(F.side k).after _ l,zero_mul]))
  have de : (y k).deg = 0 := by omega
  rw [q] at m
  have fixed : r + s*(y k).phase = 0 := by
    apply mul_left_cancel₀ F.center.top
    linear_combination r*m - (y k).phase * e F.D
  have z : F.C + F.A k*(y k).pol = 0 := by
    apply AddMonoidAlgebra.ext
    ext l
    simp only [coeff_add,Finsupp.add_apply,Term.translate,de,sub_zero,
      coeff_zero,Finsupp.zero_apply]
    apply mul_right_cancel₀ nz
    linear_combination F.C.coeff l * fixed + (y k).phase * e l
  exact mul_ne_zero (sub_ne_zero.mpr (g.ne h a).symm) (y i).pol_ne
    ((g.eq h a).symm.trans z)

theorem spin (f : Full F S) (h : Tri i j k) (e : base F i = base F j)
    (n : base F i ≠ base F k) :
    ∃ w : ℂ, w ≠ 0 ∧ First (base F i*w) ∧ ¬ First (base F k*w) := by
  obtain ⟨s,u,p⟩ := shift f h.next.next.swap n
  have d := shift_constant p
  have l := GaussianTerm.First.div_pos F.center.start (F.side i).start
  apply turn (F.side i).start (F.side k).start
  have w : base F k = base F i + (F.C.coeff 0 * s.phase + base F j * initial u) := by
    exact sub_eq_iff_eq_add'.mp d
  change (base F k / base F i).im ≠ 0
  rw [w,add_div,div_self (F.side i).head,add_div,mul_div_right_comm,mul_div_right_comm,
    ← e,div_self (F.side i).head,one_mul,add_im,one_im,zero_add,add_im]
  unfold base at *
  rcases p.next with r | r
  · rw [r,initial,ite_eq_left p.deg]
    rcases p.phase with b | b <;> simp [b] <;> linarith
  rw [initial,ite_eq_right r.ne']
  rcases p.phase with b | b <;> simp [b] <;> linarith

end Mettapedia.Combinatorics.WitnessRigidity.GaussianRay
