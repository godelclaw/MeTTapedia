import Mettapedia.Combinatorics.WitnessRigidity.PhaseChoiceEight

/-!
# An odd cycle of phases defeats the forced antipodal rule
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PhaseChoice
open Finset Complex
open scoped Classical

variable {n m : ℕ} {a : Fin n → ℂ} {q : Fin n → Fin n → ℂ} {i j k : Fin n}
  {α β γ z : ℂ}

theorem odd_obstruction (even : Even m) (odd : Odd n) (lt : 1 < n) (dvd : n ∣ m) :
    ¬ Universal m := by
  intro u
  obtain ⟨q,_,h⟩ := u n (fun _ => 1) (fun _ => one_ne_zero)
  let t := exp (2 * Real.pi * Complex.I / n)
  have e : IsPrimitiveRoot t n := isPrimitiveRoot_exp n (by omega)
  let f (i : Fin n) := t^i.val
  have pow (i) : f i ^ n = 1 := by
    unfold f
    rw [pow_right_comm,e.pow_eq_one,one_pow]
  have zero : ∑ i ∈ (univ : Finset (Fin n)), (1 : ℂ) * f i = 0 := by
    simp only [one_mul,f]
    exact (Fin.sum_univ_eq_sum_range (fun i => t^i) n).trans (e.geom_sum_eq_zero lt)
  have ne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨i,_,j,_,le,eq⟩ := h univ ne f (fun i _ => power_dvd (pow i) dvd) zero
  rw [h.equal even le rfl,neg_one_mul] at eq
  have k : f i ^ n = (-f j)^n := congrArg (fun z => z^n) eq
  simp only [odd.neg_pow,pow] at k
  norm_num at k

theorem necessary (even : Even m) (u : Universal m) : m = 2 ∨ m = 4 := by
  have eight_not : ¬ 8 ∣ m := by
    intro h
    exact eight h u
  by_cases d : 4 ∣ m
  · obtain ⟨k,e⟩ := d
    have le : k ≤ 1 := by
      by_contra! h
      have odd : Odd k := by rw [Nat.odd_iff]; omega
      exact odd_obstruction even odd h (by rw [e]; exact dvd_mul_left _ _) u
    omega
  obtain ⟨k,e⟩ := even_iff_two_dvd.mp even
  have le : k ≤ 1 := by
    by_contra! h
    have odd : Odd k := by rw [Nat.odd_iff]; omega
    exact odd_obstruction even odd h (by rw [e]; exact dvd_mul_left _ _) u
  omega

end Mettapedia.Combinatorics.WitnessRigidity.PhaseChoice
