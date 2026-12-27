import Mettapedia.Combinatorics.WitnessRigidity.GaussianTermShape

/-!
# Uniqueness for ratios of binomials with positive shifts
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianTerm
open AddMonoidAlgebra Complex PhaseChoice
open scoped Classical

variable {p q : P} {d e : ℤ} {s t : Term}

theorem binomial_le (a : Shape p d) (b : Shape q e)
    (u : 0 < s.deg) (v : 0 < t.deg)
    (h : p + q*s.pol = q + p*t.pol) : e+s.deg ≤ d+t.deg := by
  by_contra! l
  have r := congrArg (fun p : P => p.coeff (e+s.deg)) h
  simp only [coeff_add,Finsupp.add_apply,a.after _ (show d < e+s.deg by omega),
    b.after _ (show e < e+s.deg by omega),a.above l,zero_add] at r
  exact b.at_top _ r

theorem binomial_top (a : Shape p d) (b : Shape q e)
    (u : 0 < s.deg) (v : 0 < t.deg) (h : p + q*s.pol = q + p*t.pol) :
    e+s.deg = d+t.deg ∧ q.coeff e*s.phase = p.coeff d*t.phase := by
  have k := le_antisymm (binomial_le a b u v h) (binomial_le b a v u h.symm)
  have r := congrArg (fun p : P => p.coeff (e+s.deg)) h
  simp only [coeff_add,Finsupp.add_apply,a.after _ (show d < e+s.deg by omega),
    b.after _ (show e < e+s.deg by omega),Term.translate,add_sub_cancel_right,
    show e+s.deg-t.deg = d by omega,zero_add] at r
  exact ⟨k,r⟩

theorem binomial_unique {u v : Term} (a : Shape p d) (b : Shape q e)
    (ne : p ≠ q) (ls : 0 < s.deg) (lt : 0 < t.deg) (lu : 0 < u.deg) (lv : 0 < v.deg)
    (h : p + q*s.pol = q + p*t.pol) (k : p + q*u.pol = q + p*v.pol) : s = u := by
  obtain ⟨c,m⟩ := binomial_top a b ls lt h
  obtain ⟨g,n⟩ := binomial_top a b lu lv k
  have x : s*v = u*t := by
    refine Term.ext ?_ ?_
    · simp only [Term.deg_mul]
      omega
    · simp only [Term.phase_mul]
      apply mul_left_cancel₀ b.top
      linear_combination v.phase*m - t.phase*n
  have y : s.pol*v.pol = u.pol*t.pol := by simp only [← Term.pol_mul,x]
  apply Term.injective
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination s.pol*k - u.pol*h + p*y

end Mettapedia.Combinatorics.WitnessRigidity.GaussianTerm
