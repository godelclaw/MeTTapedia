import Mettapedia.Combinatorics.WitnessRigidity.GaussianRayAcute

/-!
# Equality in the counting bound forces repeated leading coefficients
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianRay
open AddMonoidAlgebra Complex PhaseChoice GaussianTerm GaussianStar Finset
open scoped Classical

variable {F : Frame} {y z : Row} {i j k : Idx} {S : Finset Row}

abbrev base (F : Frame) (i : Idx) := (F.A i).coeff 0

theorem shift_constant {s t : Term} (v : Shift F i j k s t) :
    base F j - base F i = F.C.coeff 0 * s.phase + base F k * initial t := by
  have n : 0 ≤ t.deg := v.next.elim (fun e => by rw [e,v.deg]) (fun h => h.le)
  have e := congrArg (fun p : P => p.coeff 0) v.eq
  simpa only [base,coeff_sub,Finsupp.sub_apply,coeff_add,Finsupp.add_apply,
    at_zero (F.side k) n,Term.translate,v.deg,sub_zero] using e

theorem ordered (f : Full F S) (h : Tri i j k) (n : base F i ≠ base F j)
    (le : (base F i).im ≤ (base F j).im) :
    Step (F.C.coeff 0) (base F i) (base F j) (base F k) := by
  obtain ⟨s,t,v⟩ := shift f h n
  have e := shift_constant v
  have or : Step (F.C.coeff 0) (base F i) (base F j) (base F k) ∨
      Step (F.C.coeff 0) (base F j) (base F i) (base F k) := by
    rcases v.next with r | r
    · rw [r,initial,ite_eq_left v.deg] at e
      rcases v.phase with p | p <;> rw [p] at e
      · exact .inl (.inr (by linear_combination e))
      exact .inr (.inr (by linear_combination -e))
    rw [initial,ite_eq_right r.ne',mul_zero,add_zero] at e
    rcases v.phase with p | p <;> rw [p] at e
    · exact .inl (.inl e)
    exact .inr (.inl (by linear_combination -e))
  exact or.resolve_right (fun b => le.not_gt (b.increasing F.center.start (F.side k).start))

theorem repeat_base (f : Full F S) : ∃ i j k, Tri i j k ∧ base F i = base F j := by
  by_contra! h
  obtain ⟨i,_,m⟩ := exists_min_image univ (fun j => (base F j).im) univ_nonempty
  obtain ⟨u,v,b⟩ := sides i
  have e : ∃ j k, Tri i j k ∧ (base F j).im ≤ (base F k).im := by
    rcases le_total (base F u).im (base F v).im with l | l
    · exact ⟨u,v,b.next.next,l⟩
    exact ⟨v,u,b.swap.next.next,l⟩
  obtain ⟨j,k,t,l⟩ := e
  have w := t.next.next.swap
  exact Step.impossible (ordered f t (h _ _ _ t) (m _ (mem_univ _)))
    (ordered f t.next (h _ _ _ t.next) l)
    (ordered f w (h _ _ _ w) (m _ (mem_univ _)))
    F.center.start (F.side i).start (F.side j).start (F.side k).start

end Mettapedia.Combinatorics.WitnessRigidity.GaussianRay
