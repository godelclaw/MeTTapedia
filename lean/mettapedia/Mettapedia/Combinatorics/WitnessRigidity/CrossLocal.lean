import Mettapedia.Combinatorics.WitnessRigidity.CrossJacobian

/-!
# A local dichotomy for the two derivatives

In coordinates (x,y) with x the sum, write the one-letter polynomial
as u x + v y + A x² + B xy + C y², omitting the constant. Assume one
of the radial and vertical derivatives vanishes at each sign letter.
A nonzero C kills both linear coefficients. If C vanishes, separation
requires v nonzero and the two linear coefficients have a common sign
relative to the quadratic terms.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Cross.Ternary
variable {Y : Type*} [AddCommGroup Y] [Module F Y]

theorem third (a : Y) : a+a+a = 0 := by
  have t : (1+1+1 : F) = 0 := by decide
  simpa [add_smul] using congrArg (fun c : F => c • a) t

theorem twice (a : Y) : a+a = -a := eq_neg_of_add_eq_zero_left (third a)

theorem no_two {a : Y} (h : a+a = 0) : a = 0 := by
  rw [twice] at h
  exact neg_eq_zero.mp h

def Row (D E H C : Y) :=
  (D = 0 ∨ E = 0) ∧ (D-C = 0 ∨ E+H-C = 0) ∧ (D+C = 0 ∨ E-H-C = 0)

def Local (u v A B C : Y) :=
  Row (v+B) (u-A) (v-B) C ∧ Row (v-B) (-u-A) (v+B) C

theorem Row.curved {D E H C : Y} (h : Row D E H C) (n : C ≠ 0) :
    H = -D ∧ (D = 0 → E = C) ∧ (D ≠ 0 → E = 0) := by
  by_cases d : D = 0
  · subst D
    have e := h.2.1.resolve_left (by simpa)
    have f := h.2.2.resolve_left (by simpa)
    have z : H = 0 := no_two (by linear_combination (norm := abel) e - f)
    exact ⟨by simpa,fun _ => by simpa [z,sub_eq_zero] using e,fun p => (p rfl).elim⟩
  have e := h.1.resolve_left d
  refine ⟨?_,fun p => (d p).elim,fun _ => e⟩
  rcases h.2.1 with a|a <;> rcases h.2.2 with b|b
  · exact (n (no_two (by linear_combination (norm := abel) b - a))).elim
  · linear_combination (norm := abel) a - b + e
  · linear_combination (norm := abel) a + b - e
  · exact (n (no_two (by linear_combination (norm := abel) e + e - a - b))).elim

omit [Module F Y] in
theorem Row.flat {D E H : Y} (h : Row D E H 0) (n : D ≠ 0) : E = 0 ∧ H = 0 := by
  have a := h.1.resolve_left n
  exact ⟨a,by simpa [a] using h.2.1.resolve_left (by simpa)⟩

theorem Local.curved {u v A B C : Y} (h : Local u v A B C) (n : C ≠ 0) :
    u = 0 ∧ v = 0 := by
  obtain ⟨e,g,f⟩ := h.1.curved n
  obtain ⟨_,i,j⟩ := h.2.curved n
  have z : v = 0 := no_two (by linear_combination (norm := abel) e)
  have k : u-A = -u-A := by
    by_cases b : B = 0
    · exact (g (by simp [b,z])).trans (i (by simp [b,z])).symm
    · exact (f (by simp [b,z])).trans (j (by simp [b,z])).symm
  exact ⟨no_two (by linear_combination (norm := abel) k),z⟩

theorem Local.flat {u v A B : Y} (h : Local u v A B 0) (n : v ≠ 0) :
    (u = A ∧ v = B) ∨ (u = -A ∧ v = -B) := by
  by_cases t : v+B = 0
  · have g := h.2.flat (fun e => n (no_two (by linear_combination (norm := abel) t + e)))
    exact .inr ⟨by linear_combination (norm := abel) -g.1,eq_neg_of_add_eq_zero_left t⟩
  · have g := h.1.flat t
    exact .inl ⟨sub_eq_zero.mp g.1,sub_eq_zero.mp g.2⟩

/-- Two legal backgrounds with a legal midpoint give the very same
linear terms. A vertical collision at that midpoint would break separation. -/
theorem Local.agree {u v r s A B C : Y} (h : Local u v A B C) (l : Local r s A B C)
    (g : C = 0 → v ≠ 0 ∧ s ≠ 0 ∧ v+s ≠ 0) : u = r ∧ v = s := by
  by_cases t : C = 0
  · subst C
    obtain ⟨a,b,c⟩ := g rfl
    rcases h.flat a with ⟨rfl,rfl⟩|⟨e,f⟩ <;> rcases l.flat b with ⟨k,m⟩|⟨k,m⟩ <;>
      simp_all
  · obtain ⟨x,y⟩ := h.curved t
    obtain ⟨p,q⟩ := l.curved t
    exact ⟨x.trans p.symm,y.trans q.symm⟩

end Mettapedia.Combinatorics.WitnessRigidity.Cross.Ternary
