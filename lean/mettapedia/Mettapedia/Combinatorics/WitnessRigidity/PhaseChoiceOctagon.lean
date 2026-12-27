import Mettapedia.Combinatorics.WitnessRigidity.PhaseChoiceModel

/-!
# Five coefficients that preclude every prescription for eighth-root phases
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PhaseChoice
open Finset Complex
open scoped Classical

variable {n m : ℕ} {a : Fin n → ℂ} {q : Fin n → Fin n → ℂ} {i j k : Fin n}
  {α β γ z : ℂ}

noncomputable def five (z : ℂ) : Fin 5 → ℂ :=
  ![1,1,1+z^3,1-z^2+z^3,1-z^2+z^3]

structure Octagon (z : ℂ) : Prop where
  power : IsPrimitiveRoot z 8
  fourth : z^4 = -1
  first : z ≠ 1
  second : z^2 ≠ 1
  third : z^3 ≠ 1
  top : z ≠ -1
  left : z^2 ≠ -1
  right : z^3 ≠ -1
  separate : z ≠ z^3
  another : z^2 ≠ z^3

theorem octagon (e : IsPrimitiveRoot z 8) : Octagon z := by
  have one (i : ℕ) (lo : 0 < i) (hi : i < 8) : z^i ≠ 1 := by
    rw [Ne,e.pow_eq_one_iff_dvd]
    exact Nat.not_dvd_of_pos_of_lt lo hi
  have four : z^4 = -1 := by
    apply (sq_eq_one_iff.mp ?_).resolve_left (one 4 (by decide) (by decide))
    rw [← pow_mul]
    exact e.pow_eq_one
  have neg (i : ℕ) (lt : i < 4) : z^i ≠ -1 :=
    fun h => lt.ne (e.pow_inj (by omega) (by decide) (h.trans four.symm))
  refine ⟨e,four,e.ne_one (by decide),one 2 (by decide) (by decide),one 3 (by decide)
    (by decide),by simpa using neg 1 (by decide),neg 2 (by decide),neg 3 (by decide),?_,?_⟩
  · intro h
    exact (by decide : 1 ≠ (3 : ℕ)) (e.pow_inj (by decide) (by decide) (by simpa using h))
  · exact fun h => (by decide : 2 ≠ (3 : ℕ)) (e.pow_inj (by decide) (by decide) h)

theorem Octagon.nonzero (h : Octagon z) : ∀ i, five z i ≠ 0 := by
  have b : 1+z^3 ≠ 0 := fun e => h.right (eq_neg_of_add_eq_zero_right e)
  have c : 1-z^2+z^3 ≠ 0 := by
    have e : (1-z^2+z^3) * (1+z+z^2) = 1 := by
      linear_combination z * h.fourth
    exact left_ne_zero_of_mul_eq_one e
  intro i
  fin_cases i
  · exact one_ne_zero
  · exact one_ne_zero
  · exact b
  · exact c
  · exact c

theorem force_pair {a b x y : ℂ} (e : a ≠ b)
    (u : a = x ∨ b = y) (v : b = x ∨ a = y) : a = x ∨ b = x := by
  rcases u with h | h
  · exact .inl h
  rcases v with l | l
  · exact .inr l
  exact (e (l.trans h.symm)).elim

end Mettapedia.Combinatorics.WitnessRigidity.PhaseChoice
