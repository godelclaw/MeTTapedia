import Mettapedia.Combinatorics.WitnessRigidity.BlockLiftPairs

/-!
# A power law for arbitrary partitions of the common-item relation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BlockLift
open Finset CommonItem IntervalBoxes
open scoped Classical

variable {I U B : Type*} [Fintype I] [Fintype U] [DecidableEq U] [Fintype B]

omit [Fintype B] in
theorem large [Nonempty U] {C : B → U → Option Bool} (h : DisjointCover any C) :
    ∃ b, Fintype.card U / 2 ≤ (univ.filter fun u => C b u = some false).card := by
  choose f hf using fun u : U => (h.1 (point u)).mp ⟨u,by simp [point]⟩
  let m := Fintype.card U
  have row (u : U) : ∑ v, (if v = u then 0 else 1 : ℕ) = m-1 := by
    rw [← sum_erase_add _ _ (mem_univ u)]
    have e : ∀ v ∈ (univ.erase u), (if v = u then 0 else 1 : ℕ) = 1 :=
      fun v hv => ite_eq_right (mem_erase.mp hv).1
    rw [sum_congr rfl e]
    simp [m]
  have a : ∑ _ : U, (m-1) ≤ ∑ u, ∑ v, (arc C f u v + arc C f v u) := by
    apply sum_le_sum
    intro u _
    rw [← row u]
    exact sum_le_sum fun v _ => edge h f hf u v
  simp_rw [sum_add_distrib] at a
  rw [sum_comm (f := fun u v => arc C f v u),← sum_add_distrib] at a
  by_contra! e
  apply a.not_gt
  apply sum_lt_sum_of_nonempty univ_nonempty
  intro u _
  have g : ∑ v, arc C f u v = (univ.filter fun v => C (f u) v = some false).card := by
    simp [arc]
  rw [g]
  have z := e (f u)
  unfold m
  omega

theorem degree [Nonempty U] {n s : ℕ} (pos : 0 < s) (h : Weighted (any (U := U)) s n) :
    s ^ (Fintype.card U / 2) ≤ n := by
  obtain ⟨d,C,c,p⟩ := h
  obtain ⟨b,hb⟩ := large c
  rw [polynomial] at p
  apply le_trans _ p
  exact (Nat.pow_le_pow_right pos hb).trans (single_le_sum
    (f := fun b => s ^ (univ.filter fun u => C b u = some false).card)
    (fun _ _ => Nat.zero_le _) (mem_univ b))

/-- The box sides can be arbitrary sets of private input strings. -/
theorem power [Nonempty U] {n : ℕ} (size : Fintype.card U ≤ Fintype.card I)
    (h : Count (hit (I := I) (U := U)) True n) :
    (Fintype.card I / Fintype.card U) ^ (Fintype.card U / 2) ≤ n := by
  have pos := Nat.div_pos size Fintype.card_pos
  exact degree pos (common_lower pos (by rw [mul_comm]; apply Nat.div_mul_le_self) h)

end Mettapedia.Combinatorics.WitnessRigidity.BlockLift
