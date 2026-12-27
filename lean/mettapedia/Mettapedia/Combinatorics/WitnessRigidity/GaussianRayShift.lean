import Mettapedia.Combinatorics.WitnessRigidity.GaussianStarEquality

/-!
# What a missed pair with unequal initial coefficients determines
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianRay
open AddMonoidAlgebra Complex PhaseChoice GaussianTerm GaussianStar Finset
open scoped Classical

variable {F : Frame} {y z : Row} {i j k : Idx} {S : Finset Row}

theorem unique_phase {r s : Term} (er : r.deg = 0) (es : s.deg = 0)
    (fr : r.phase = I ∨ r.phase = -I) (fs : s.phase = I ∨ s.phase = -I) :
    r = s ∨ r = -s := by
  have p : r.phase = s.phase ∨ r.phase = -s.phase := by
    rcases fr with h | h <;> rcases fs with t | t <;> simp [h,t]
  exact p.imp (Term.ext (er.trans es.symm)) (Term.ext (er.trans es.symm))

theorem other_one (f : Full F S) (h : Tri i j k) (p : y ∈ S) (g : Gap y k)
    (a : (y i).deg = 0) (b : (y k).deg = 0) : y k = 1 := by
  have e := (g.pair h).1
  have n : (y k).phase ≠ -1 := fun v => g.1 k (Term.ext b v)
  rcases fourth_cases (y k).quartic with t | t | t
  · exact Term.ext b t
  · exact (n t).elim
  rcases unique_phase b a t (g.phase h a) with u | u
  · have m : Gap y i := ⟨g.1,k,j,h.next.swap,by rw [u,e],b.le,by rw [a,b]⟩
    exact (h.2.2 (f.one_gap p g m)).elim
  have m : Gap y j := ⟨g.1,i,k,h.next.next.swap,u,a.le,by rw [e,Term.deg_neg]⟩
  exact (h.2.1 (f.one_gap p m g)).elim

structure Shift (F : Frame) (i j k : Idx) (s t : Term) : Prop where
  phase : s.phase = I ∨ s.phase = -I
  deg : s.deg = 0
  next : t = s ∨ 0 < t.deg
  eq : F.A j - F.A i = F.C*s.pol + F.A k*t.pol

theorem shift (f : Full F S) (h : Tri i j k)
    (n : (F.A i).coeff 0 ≠ (F.A j).coeff 0) : ∃ s t, Shift F i j k s t := by
  obtain ⟨y,p,g⟩ := f.gap k
  have b := f.ok _ p
  have e := (g.pair h).2.1.eq_or_lt.resolve_right (fun l => n (g.tie h b l))
  refine ⟨(y i)⁻¹,y k*(y i)⁻¹,?_,by simp [e],?_,?_⟩
  · rcases g.phase h e with u | u <;> simp [u]
  · have m : 0 ≤ (y k).deg := e ▸ (g.pair h).2.2
    rcases m.eq_or_lt with l | l
    · exact .inl (by rw [other_one f h p g e l.symm,one_mul])
    exact .inr (by simpa [e] using l)
  · rw [Term.pol_mul,← mul_assoc,← add_mul,g.eq h b,mul_assoc,Term.inverse,mul_one]

end Mettapedia.Combinatorics.WitnessRigidity.GaussianRay
