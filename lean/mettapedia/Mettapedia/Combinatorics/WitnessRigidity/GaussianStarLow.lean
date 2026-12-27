import Mettapedia.Combinatorics.WitnessRigidity.GaussianStarHigh

/-!
# Signs determine the missed point when the center is at minimum height
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianStar
open AddMonoidAlgebra Complex PhaseChoice GaussianTerm Finset
open scoped Classical

variable {F : Frame} {y z : Row} {i j k : Idx}

noncomputable def initial (u : Term) : ℂ := if u.deg = 0 then u.phase else 0

theorem initial_nonneg {u : Term} (ne : u ≠ -1) : 0 ≤ (initial u).re := by
  unfold initial
  split
  next e =>
    rcases fourth_cases u.quartic with t | t | t | t
    · simp [t]
    · exact (ne (Term.ext e t)).elim
    · simp [t]
    simp [t]
  simp

theorem at_zero {p : P} {d : ℤ} {u : Term} (h : Shape p d) (le : 0 ≤ u.deg) :
    (p*u.pol).coeff 0 = p.coeff 0 * initial u := by
  rcases le.eq_or_lt with e | e
  · simp [Term.translate,initial,e.symm]
  simp [h.below e,initial,e.ne']

theorem Gap.phase (g : Gap y k) (h : Tri i j k) (l : (y i).deg = 0) :
    (y i).phase = I ∨ (y i).phase = -I := by
  rcases fourth_cases (y i).quartic with t | t | t | t
  · exact (g.1 j (show y j = -1 from ((g.pair h).1.trans
      (congrArg Neg.neg (show y i = 1 from Term.ext l t))))).elim
  · exact (g.1 i (Term.ext l t)).elim
  · exact .inl t
  exact .inr t

theorem Gap.low (g : Gap y k) (h : Tri i j k) (a : F.Solves y) (l : (y i).deg = 0) :
    F.C.coeff 0 + (F.A k).coeff 0 * initial (y k) =
      ((F.A j).coeff 0 - (F.A i).coeff 0) * (y i).phase := by
  have le : 0 ≤ (y k).deg := l ▸ (g.pair h).2.2
  have e := congrArg (fun p : P => p.coeff 0) (g.eq h a)
  simpa only [coeff_add,Finsupp.add_apply,at_zero (F.side k) le,
    Term.translate,l,sub_zero,coeff_sub,Finsupp.sub_apply] using e

theorem Gap.sign (g : Gap y k) (h : Tri i j k) (a : F.Solves y) (l : (y i).deg = 0) :
    0 < ((((F.A j).coeff 0 - (F.A i).coeff 0) / (F.A k).coeff 0) * (y i).phase).re := by
  have p := GaussianTerm.First.div_pos F.center.start (F.side k).start
  have n := initial_nonneg (g.1 k)
  rw [div_mul_eq_mul_div,← g.low h a l,add_div,mul_div_cancel_left₀ _
    (F.side k).head,add_re]
  exact add_pos_of_pos_of_nonneg p n

theorem Gap.strict (g : Gap y k) (h : Tri i j k) (a : F.Solves y)
    (tie : (F.A i).coeff 0 = (F.A j).coeff 0) : (y i).deg < 0 := by
  rcases (g.pair h).2.1.lt_or_eq with l | l
  · exact l
  have e := g.sign h a l
  simp [tie] at e

end Mettapedia.Combinatorics.WitnessRigidity.GaussianStar
