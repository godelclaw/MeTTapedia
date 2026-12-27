import Mettapedia.Combinatorics.WitnessRigidity.PhaseChoiceOctagon

/-!
# Swapped copies restrict both quotients touching the middle entry
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PhaseChoice
open Finset Complex
open scoped Classical

variable {m : ℕ} {q : Fin 5 → Fin 5 → ℂ} {z : ℂ}

theorem left_forced (p : Hits m (five z) q) (e : Octagon z)
    (even : Even m) (hz : z^m = 1) : 1 = -q 0 2 ∨ z^3 = -q 0 2 := by
  have pair := p.equal even (show (0 : Fin 5) < 1 by decide) rfl
  have h {α β γ : ℂ} := p.three (α := α) (β := β) (γ := γ)
    (show (0 : Fin 5) < 1 by decide) (show (1 : Fin 5) < 2 by decide)
  have hc : (z^3)^m = 1 := by rw [pow_right_comm,hz,one_pow]
  have u := h (one_pow m) hc even.neg_one_pow (by simp [five])
  have v := h hc (one_pow m) even.neg_one_pow (by simp [five])
  have r : 1 ≠ -(z^3) := fun h => e.right (neg_eq_iff_eq_neg.mp h.symm)
  simp only [pair,neg_mul,one_mul,mul_neg,mul_one,r,e.right,false_or] at u v
  exact force_pair e.third.symm u v

theorem right_forced (p : Hits m (five z) q) (e : Octagon z)
    (even : Even m) (hz : z^m = 1) : z^2 = q 2 3 ∨ z = q 2 3 := by
  have pair := p.equal even (show (3 : Fin 5) < 4 by decide) rfl
  have h {α β γ : ℂ} := p.three (α := α) (β := β) (γ := γ)
    (show (2 : Fin 5) < 3 by decide) (show (3 : Fin 5) < 4 by decide)
  have hc : (z^2)^m = 1 := by rw [pow_right_comm,hz,one_pow]
  have u := h hc (one_pow m) hz (by
    simp [five]
    linear_combination (z+1) * e.fourth)
  have v := h hc hz (one_pow m) (by
    simp [five]
    linear_combination (z+1) * e.fourth)
  have r : 1 ≠ -z := fun h => e.top (neg_eq_iff_eq_neg.mp h.symm)
  simp only [pair,neg_mul,one_mul,mul_one,r,e.top,or_false] at u v
  by_cases a : z^2 = q 2 3
  · exact .inl a
  right
  have f := u.resolve_left a
  rcases v with v | v
  · exact mul_right_cancel₀ (e.power.ne_zero (by decide)) (by rw [← v]; ring)
  have nz := pow_ne_zero 2 (e.power.ne_zero (by decide))
  exact (e.first (mul_left_cancel₀ nz (by rw [← v] at f; rw [mul_one]; exact f.symm))).elim

end Mettapedia.Combinatorics.WitnessRigidity.PhaseChoice
