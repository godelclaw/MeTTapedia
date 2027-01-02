import Mettapedia.Combinatorics.WitnessRigidity.SpliceFraction

/-!
# Fractional witnesses and their matching certificates multiply
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
open Finset
open scoped Classical BigOperators

noncomputable section

variable {I C Z J : Type*} [Fintype I] [Fintype C] [Fintype Z] [Fintype J]
variable {P A U : (I → C) → (I → Z) → ℚ}

attribute [local instance high] pairDec

omit [Fintype Z] in
theorem Fractional.power (h : Fractional P) (J : Type*) [Fintype J] :
    Fractional (tensor J P) := by
  refine ⟨fun _ _ => prod_nonneg fun _ _ => h.nonneg _ _,?_⟩
  intro p
  let f (j : J) (c : I → C) := P c (fun i => p (j,i) (c i))
  have he (j : J) : ∑ c, f j c = 1 := h.covers (fun i => p (j,i))
  rw [← Equiv.sum_comp (Equiv.curry J I C).symm]
  change ∑ c : J → I → C, ∏ j, f j (c j) = 1
  rw [← Fintype.prod_sum f]
  simp [he]

theorem tensor_cost (P A : (I → C) → (I → Z) → ℚ) (J : Type*) [Fintype J] :
    cost (tensor J P) (tensor J A) = (cost P A) ^ Fintype.card J := by
  simp only [cost,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  let f (c : I → C) (x : I → Z) := P c x * A c x
  have he (c : J → I → C) :
      (∑ x, tensor J P ((Equiv.curry J I C).symm c) x *
        tensor J A ((Equiv.curry J I C).symm c) x) = ∏ j, ∑ z, f (c j) z := by
    rw [← Equiv.sum_comp (Equiv.curry J I Z).symm,Fintype.prod_sum]
    apply sum_congr rfl
    intro x _
    rw [tensor,tensor,← prod_mul_distrib]
    rfl
  rw [← Equiv.sum_comp (Equiv.curry J I C).symm]
  simp_rw [he]
  rw [← Fintype.prod_sum (fun (_ : J) c => ∑ z, f c z)]
  simp [f]

variable [Nonempty C] [Nonempty Z]

theorem fraction_power_optimum (hp : Fractional P) (hu : NoSignal U)
    (hu' : ∀ c x, A c x ≤ U c x) (ha : ∀ c x, 0 ≤ A c x)
    {r : ℚ} (hv : cost P A = r) (d : I → C) (ht : ∑ x, U d x = r)
    (J : Type*) [Fintype J] :
    Fractional (tensor J P) ∧ cost (tensor J P) (tensor J A) = r^Fintype.card J ∧
    ∀ Q, Fractional Q → cost Q (tensor J A) ≤ r^Fintype.card J := by
  refine ⟨hp.power J,by rw [tensor_cost,hv],fun Q hq => ?_⟩
  have hb := hq.bound (hu.tensor J) (A := tensor J A)
    (fun _ _ => prod_le_prod₀ (fun _ _ => ha _ _) fun _ _ => hu' _ _) (fun ji => d ji.2)
  have he := parallel_mass J (fun _ => d) U
  rw [ht] at he
  refine hb.trans_eq ?_
  convert he using 2
  all_goals first | rfl | (congr 1; exact Subsingleton.elim _ _)

end

end Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
