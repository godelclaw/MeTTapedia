import Mettapedia.Combinatorics.WitnessRigidity.PhaseChoiceForced

/-!
# Two triangle tests force incompatible quotients on the same pair
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PhaseChoice
open Finset Complex
open scoped Classical

variable {m : ℕ} {q : Fin 5 → Fin 5 → ℂ} {z : ℂ}

theorem Octagon.not_hits (e : Octagon z) (even : Even m) (hz : z^m = 1) :
    ¬ Hits m (five z) q := by
  intro p
  have l := left_forced p e even hz
  have r := right_forced p e even hz
  have h {α β γ : ℂ} := p.three (α := α) (β := β) (γ := γ)
    (show (0 : Fin 5) < 2 by decide) (show (2 : Fin 5) < 3 by decide)
  have hc : (z^2)^m = 1 := by rw [pow_right_comm,hz,one_pow]
  have hn : (-z)^m = 1 := by rw [even.neg_pow,hz]
  have a := h hc even.neg_one_pow (one_pow m) (by simp [five]; ring)
  have b := h hz even.neg_one_pow hn (by
    simp [five]
    linear_combination -e.fourth)
  simp only [mul_neg,mul_one] at a b
  have eq : z^2 = q 0 3 := by
    rcases a with a | a | a
    · exact (l.elim (fun h => e.second (a.trans h.symm))
        (fun h => e.another (a.trans h.symm))).elim
    · exact a
    exact (r.elim (fun h => e.left (h.trans a.symm))
      (fun h => e.top (h.trans a.symm))).elim
  rcases b with b | b | b
  · exact l.elim (fun h => e.first (b.trans h.symm))
      (fun h => e.separate (b.trans h.symm))
  · exact e.left (eq.trans (mul_right_cancel₀ (e.power.ne_zero (by decide))
      (by rw [neg_mul,one_mul]; exact (neg_eq_iff_eq_neg.mpr b).symm)))
  have one : q 2 3 * z = 1 := (neg_inj.mp b).symm
  rcases r with r | r
  · rw [← r,← pow_succ] at one
    exact e.third one
  · rw [← r,← sq] at one
    exact e.second one

theorem eight (d : 8 ∣ m) : ¬ Universal m := by
  let z := exp (2 * Real.pi * Complex.I / 8)
  have h : IsPrimitiveRoot z 8 := by simpa [z] using isPrimitiveRoot_exp 8 (by decide)
  have e := octagon h
  have even := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 8) d)
  intro u
  obtain ⟨q,_,hit⟩ := u _ _ e.nonzero
  exact e.not_hits even (power_dvd h.pow_eq_one d) hit

end Mettapedia.Combinatorics.WitnessRigidity.PhaseChoice
