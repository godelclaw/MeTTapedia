import Mettapedia.Combinatorics.WitnessRigidity.TwinBlocks

/-!
# Counting all graph incidences by evaluation
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Twin

open Lift

variable {X Z : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Z] [Module F Z]
  [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z] [Fintype (X →ₗ[F] Z)]
  {D : Finset (X × Z)}

def sectionAt (D : Finset (X × Z)) (L : X →ₗ[F] Z) :=
  D.filter fun p => L p.1 = p.2

omit [DecidableEq X] [Fintype X] in
theorem uniform (d : X) (v : d ≠ 0) (e : Z) :
    (∑ L : X →ₗ[F] Z, if L d = e then (1:ℕ) else 0) * Fintype.card Z =
      Fintype.card (X →ₗ[F] Z) := by
  obtain ⟨f,g⟩ := Projective.exists_dual_eq_one F v
  have move (b : Z) :
      (∑ L : X →ₗ[F] Z, if L d = e then (1:ℕ) else 0) =
      (∑ L : X →ₗ[F] Z, if L d = b then (1:ℕ) else 0) := by
    refine Fintype.sum_equiv (Equiv.addRight (f.smulRight (b-e))) _ _ ?_
    intro L
    simp only [Equiv.coe_addRight,LinearMap.add_apply,LinearMap.smulRight_apply,g,one_smul]
    have h : L d + (b-e) = b ↔ L d = e := by
      rw [← add_sub_assoc,sub_eq_iff_eq_add,add_comm]
      simp
    simp only [h]
  have agg := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun b _ => move b)
  rw [sum_const,card_univ,smul_eq_mul,mul_comm,sum_comm] at agg
  simpa using agg

omit [DecidableEq X] [Fintype X] in
theorem total (D : Finset (X × Z)) (n : ∀ p ∈ D, p.1 ≠ 0) :
    (∑ L, (sectionAt D L).card) * Fintype.card Z =
      D.card * Fintype.card (X →ₗ[F] Z) := by
  have h (L) : (sectionAt D L).card = ∑ p ∈ D, if L p.1 = p.2 then 1 else 0 := by
    simp [sectionAt]
  simp_rw [h]
  rw [sum_comm,sum_mul]
  simpa only [sum_const,smul_eq_mul] using
    sum_congr (s₁ := D) (s₂ := D) rfl (fun p h => uniform p.1 (n p h) p.2)

end Twin
end Mettapedia.Combinatorics.WitnessRigidity
