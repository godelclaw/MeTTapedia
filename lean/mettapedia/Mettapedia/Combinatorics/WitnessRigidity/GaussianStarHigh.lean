import Mettapedia.Combinatorics.WitnessRigidity.GaussianStarMinimum

/-!
# Reading the opposite end of the Laurent equation when the center trails
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianStar
open AddMonoidAlgebra Complex PhaseChoice GaussianTerm Finset
open scoped Classical

variable {F : Frame} {y z : Row} {i j k : Idx}

theorem Gap.high (g : Gap y k) (h : Tri i j k) (a : F.Solves y) (l : (y i).deg < 0) :
    F.d k + (y k).deg = F.D ∧
    F.C.coeff F.D + (F.A k).coeff (F.d k) * (y k).phase = 0 := by
  have far (u : ℤ) (le : F.D ≤ u) :
      F.C.coeff u + (F.A k * (y k).pol).coeff u = 0 := by
    have e := g.eq h a
    rw [sub_mul] at e
    have r := congrArg (fun p : P => p.coeff u) e
    have hi := F.high i
    have hj := F.high j
    simpa only [coeff_add,Finsupp.add_apply,coeff_sub,Finsupp.sub_apply,
      (F.side i).above (s := y i) (i := u) (by omega),
      (F.side j).above (s := y i) (i := u) (by omega),sub_zero] using r
  have d : F.d k + (y k).deg = F.D := by
    rcases lt_trichotomy (F.d k + (y k).deg) F.D with e | e | e
    · have r := far _ le_rfl
      rw [(F.side k).above e,add_zero] at r
      exact (F.center.top r).elim
    · exact e
    have r := far _ e.le
    rw [F.center.after _ e,zero_add] at r
    exact ((F.side k).at_top _ r).elim
  refine ⟨d,?_⟩
  simpa only [Term.translate,show F.D - (y k).deg = F.d k by omega] using far _ le_rfl

theorem Gap.tie (g : Gap y k) (h : Tri i j k) (a : F.Solves y) (l : (y i).deg < 0) :
    (F.A i).coeff 0 = (F.A j).coeff 0 := by
  have hi := (g.high h a l).1
  have le := F.high k
  have r := congrArg (fun p : P => p.coeff (y i).deg) (g.eq h a)
  have e : (y i).deg < (y k).deg := by omega
  simp only [coeff_add,Finsupp.add_apply,F.center.before _ l,(F.side k).below e,
    zero_add,Term.translate,sub_self,coeff_sub,Finsupp.sub_apply] at r
  exact (sub_eq_zero.mp ((mul_eq_zero.mp r.symm).resolve_right (y i).nz)).symm

theorem Gap.ne (g : Gap y k) (h : Tri i j k) (a : F.Solves y) : F.A i ≠ F.A j := by
  intro e
  have t := g.eq h a
  rw [e,sub_self,zero_mul] at t
  have q : F.C = F.A k * (-(y k)).pol := by
    rw [Term.pol_neg,mul_neg]
    exact eq_neg_of_add_eq_zero_left t
  have eq := (F.center.ratio (F.side k) q).1
  exact g.1 k (Term.injective (by rw [Term.pol_neg,← eq,Term.pol_neg,neg_neg]))

theorem Gap.unique (g : Gap y k) (b : Gap z k) (h : Tri i j k)
    (a : F.Solves y) (c : F.Solves z) (e : y k = z k) : y = z := by
  have f := g.eq h a
  rw [e,b.eq h c] at f
  have p := Term.injective (mul_left_cancel₀ (sub_ne_zero.mpr (g.ne h a).symm) f.symm)
  exact h.ext p (by rw [(g.pair h).1,(b.pair h).1,p]) e

end Mettapedia.Combinatorics.WitnessRigidity.GaussianStar
