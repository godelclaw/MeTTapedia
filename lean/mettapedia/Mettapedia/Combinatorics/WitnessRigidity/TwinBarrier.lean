import Mettapedia.Combinatorics.WitnessRigidity.TwinUniform

/-!
# A sharp bound for symmetric sets meeting all linear graphs
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Twin

open Lift

variable {X Z : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Z] [Module F Z]
  [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z] [Fintype (X →ₗ[F] Z)]
  {D : Finset (X × Z)}

structure Barrier (D : Finset (X × Z)) : Prop where
  active : ∀ p ∈ D, p.1 ≠ 0
  rev : ∀ p ∈ D, -p ∈ D
  hits : Blocks (D : Set (X × Z))

omit [Fintype X] [Fintype Z] [Fintype (X →ₗ[F] Z)] in
theorem Barrier.pair (h : Barrier D) (L : X →ₗ[F] Z)
    {p : X × Z} (v : p ∈ sectionAt D L) :
    ({p,-p} : Finset _) ⊆ sectionAt D L ∧ ({p,-p} : Finset _).card = 2 := by
  obtain ⟨i,j⟩ := mem_filter.mp v
  have g : -p ∈ sectionAt D L := mem_filter.mpr ⟨h.rev _ i,by simp [j]⟩
  have e : p ≠ -p := by
    intro w
    have d : p.1 = -p.1 := congrArg Prod.fst w
    exact h.active _ i (neg_eq_zero.mp ((twice _).symm.trans (eq_neg_iff_add_eq_zero.mp d)))
  exact ⟨by simp [insert_subset_iff,v,g],by simp [e]⟩

omit [Fintype X] [Fintype Z] [Fintype (X →ₗ[F] Z)] in
theorem Barrier.two (h : Barrier D) (L : X →ₗ[F] Z) :
    2 ≤ (sectionAt D L).card := by
  obtain ⟨d,v⟩ := h.hits L
  obtain ⟨i,j⟩ := h.pair L (p := (d,L d)) (mem_filter.mpr ⟨v,rfl⟩)
  exact j.ge.trans (card_le_card i)

omit [Fintype X] in
theorem Barrier.bound (h : Barrier D) : 2 * Fintype.card Z ≤ D.card := by
  have v := sum_le_sum (s := univ) (fun L _ => h.two L)
  rw [sum_const,card_univ,smul_eq_mul] at v
  have e := Nat.mul_le_mul_right (Fintype.card Z) v
  rw [total _ h.active,mul_assoc,mul_comm (Fintype.card (X →ₗ[F] Z))] at e
  exact Nat.le_of_mul_le_mul_right e Fintype.card_pos

end Twin
end Mettapedia.Combinatorics.WitnessRigidity
