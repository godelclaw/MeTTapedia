import Mettapedia.Combinatorics.WitnessRigidity.PhaseChoiceModel

/-!
# Orienting each coefficient into a half-open quadrant
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PhaseChoice
open Finset Complex
open scoped Classical

variable {n m : ℕ} {a : Fin n → ℂ} {q : Fin n → Fin n → ℂ} {i j k : Fin n}
  {α β γ z : ℂ}

def First (z : ℂ) : Prop := 0 < z.re ∧ 0 ≤ z.im

theorem fourth_cases (h : z^4 = 1) : z = 1 ∨ z = -1 ∨ z = I ∨ z = -I := by
  rcases sq_eq_one_iff.mp (show (z^2)^2 = 1 by rw [← pow_mul]; exact h) with e | e
  · rcases sq_eq_one_iff.mp e with l | l <;> simp [l]
  exact .inr (.inr (sq_eq_sq_iff_eq_or_eq_neg.mp (e.trans I_sq.symm)))

theorem orient (h : z ≠ 0) : ∃ t : ℂ, t^4 = 1 ∧ First (z*t) := by
  have p : I^4 = 1 := by rw [show 4 = 2*2 from rfl, pow_mul,I_sq]; norm_num
  have u : (-I)^4 = 1 := by rw [Even.neg_pow (by decide : Even 4),p]
  have v : (-1 : ℂ)^4 = 1 := by norm_num
  have nz : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra! e
    exact h (ext e.1 e.2)
  rcases lt_trichotomy 0 z.re with l | l | l
  · rcases le_or_gt 0 z.im with r | r
    · exact ⟨1,one_pow _,by simpa [First] using And.intro l r⟩
    exact ⟨I,p,by simpa [First] using And.intro r l.le⟩
  · have nz' := nz.resolve_left (not_not.mpr l.symm)
    rcases lt_or_gt_of_ne nz' with r | r
    · exact ⟨I,p,by simpa [First] using And.intro r l.le⟩
    exact ⟨-I,u,by simpa [First] using And.intro r l.ge⟩
  rcases le_or_gt z.im 0 with r | r
  · exact ⟨-1,v,by simpa [First] using And.intro l r⟩
  exact ⟨-I,u,by simpa [First] using And.intro r l.le⟩

theorem fourth_nonzero (h : z^4 = 1) : z ≠ 0 := by
  intro e
  simp [e] at h

end Mettapedia.Combinatorics.WitnessRigidity.PhaseChoice
