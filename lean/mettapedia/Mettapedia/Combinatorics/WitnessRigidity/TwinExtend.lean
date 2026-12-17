import Mettapedia.Combinatorics.WitnessRigidity.TwinBarrier

/-!
# The least barriers have a single input direction up to sign
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Twin

open Lift

variable {X Z : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Z] [Module F Z]
  [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z] [Fintype (X →ₗ[F] Z)]
  {D : Finset (X × Z)}

omit [Fintype X] in
theorem Barrier.only (h : Barrier D) (size : D.card ≤ 2 * Fintype.card Z)
    (L : X →ₗ[F] Z) {p : X × Z} (v : p ∈ sectionAt D L) :
    sectionAt D L = {p,-p} := by
  obtain ⟨i,j⟩ := h.pair L v
  symm
  apply eq_of_subset_of_card_le i
  rw [j]
  by_contra! e
  have g : (∑ _ : X →ₗ[F] Z, 2) < ∑ M, (sectionAt D M).card :=
    sum_lt_sum (fun M _ => h.two M) ⟨L,mem_univ _,e⟩
  have t := Nat.mul_lt_mul_of_pos_right g (Fintype.card_pos (α := Z))
  rw [total _ h.active,sum_const,card_univ,smul_eq_mul,mul_assoc,
    mul_comm (Fintype.card (X →ₗ[F] Z))] at t
  exact t.not_ge (Nat.mul_le_mul_right _ size)

omit [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z] [Fintype (X →ₗ[F] Z)] in
theorem extend_two (p q : X × Z) (i : p.1 ≠ 0) (j : q.1 ≠ 0)
    (a : q.1 ≠ p.1) (b : q.1 ≠ -p.1) :
    ∃ L : X →ₗ[F] Z, L p.1 = p.2 ∧ L q.1 = q.2 := by
  obtain ⟨f,k⟩ := Projective.exists_dual_eq_one F i
  let R : X →ₗ[F] X := LinearMap.id - f.smulRight p.1
  have n : R q.1 ≠ 0 := by
    intro v
    have d : q.1 = f q.1 • p.1 := sub_eq_zero.mp v
    rcases (by decide : ∀ t : F, t = 0 ∨ t = 1 ∨ t = -1) (f q.1) with g|g|g
    · exact j (by simpa [g] using d)
    · exact a (by simpa [g] using d)
    · exact b (by simpa [g] using d)
  obtain ⟨g,u⟩ := Projective.exists_dual_eq_one F n
  have l : R p.1 = 0 := by simp [R,k]
  exact ⟨f.smulRight p.2 + (g ∘ₗ R).smulRight (q.2 - f q.1 • p.2),
    by simp [l,k],by simp [u]⟩

end Twin
end Mettapedia.Combinatorics.WitnessRigidity
