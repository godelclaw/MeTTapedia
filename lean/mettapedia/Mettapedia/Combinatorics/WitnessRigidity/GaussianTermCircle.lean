import Mettapedia.Combinatorics.WitnessRigidity.GaussianTermReflect

/-!
# Two phased translates have at most two decompositions of a nonzero sum
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianTerm
open AddMonoidAlgebra Complex PhaseChoice
open scoped Classical

variable {p q : P} {d e : ℤ} {s t : Term}

variable {r : P} {u v w z : Term}

theorem reflected (h : p*s.pol + q*t.pol = r) :
    adj p*t.pol + adj q*s.pol = adj r*s.pol*t.pol := by
  have a : adj p*(s⁻¹).pol + adj q*(t⁻¹).pol = adj r := by
    rw [← adj_mul,← adj_mul,adj,← reflect_add,h]
  linear_combination s.pol*t.pol*a - adj p*t.pol*s.inverse - adj q*s.pol*t.inverse

theorem quadratic (h : p*s.pol + q*t.pol = r) :
    adj r*p*s.pol^2 + (adj q*q-adj p*p-adj r*r)*s.pol + adj p*r = 0 := by
  linear_combination q * reflected h + (adj r*s.pol-adj p)*h

theorem roots {A B C x y : P}
    (h : A*x^2+B*x+C = 0) (k : A*y^2+B*y+C = 0) (ne : x ≠ y) :
    A*(x+y)+B = 0 := by
  apply (mul_eq_zero.mp (show (x-y)*(A*(x+y)+B) = 0 by linear_combination h-k)).resolve_left
  exact sub_ne_zero.mpr ne

theorem two (pn : p ≠ 0) (rn : r ≠ 0)
    (a : p*s.pol + q*t.pol = r) (b : p*u.pol + q*v.pol = r)
    (c : p*w.pol + q*z.pol = r) (ne : s ≠ u) : w = s ∨ w = u := by
  by_cases e : w = s
  · exact .inl e
  have h := roots (quadratic a) (quadratic b) (Term.injective.ne ne)
  have k := roots (quadratic a) (quadratic c) (Term.injective.ne (Ne.symm e))
  exact .inr (Term.injective (add_left_cancel
    (mul_left_cancel₀ (mul_ne_zero (adj_ne rn) pn) (add_right_cancel (k.trans h.symm)))))

end Mettapedia.Combinatorics.WitnessRigidity.GaussianTerm
