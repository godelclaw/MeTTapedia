import Mettapedia.Combinatorics.WitnessRigidity.LinearBudgetAlternative

/-!
# Equality constraints admit signed multipliers
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LinearBudget
open Finset JointTest
open scoped Classical

variable {I X : Type*} [Fintype X]

noncomputable section

variable [Fintype I] {g : I → X → ℝ} {a f : X → ℝ}

def Implication (g : I → X → ℝ) (a f : X → ℝ) :=
  ∀ w : X → ℝ, (∀ x, 0 ≤ w x) → (∀ i, mean w (g i) = 0) →
    mean w a ≤ 0 → mean w f ≤ 0

def tests (g : I → X → ℝ) (a : X → ℝ) : I ⊕ I ⊕ Unit → X → ℝ :=
  Sum.elim g (Sum.elim (fun i => -g i) (fun _ => a))

theorem Implication.prices (h : Implication g a f) :
    ∃ (l : ℝ) (u : I → ℝ), 0 ≤ l ∧
      ∀ x, f x ≤ l * a x + charge univ u g x := by
  have hc : Consequence univ (tests g a) f := by
    intro w hw hh
    apply h w hw _ (hh (.inr (.inr ())) (mem_univ _))
    intro i
    have hu : mean w (-g i) ≤ 0 := hh (.inr (.inl i)) (mem_univ _)
    rw [show mean w (-g i) = -mean w (g i) by simp [mean,mul_neg,sum_neg_distrib]] at hu
    exact le_antisymm (hh (.inl i) (mem_univ _)) (neg_nonpos.mp hu)
  obtain ⟨v,hv,he⟩ := covered hc
  refine ⟨v (.inr (.inr ())),fun i => v (.inl i) - v (.inr (.inl i)),hv _,?_⟩
  intro x
  apply le_trans (he x)
  simp only [charge,Fintype.sum_sum_type,tests,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,
    mul_neg,sum_neg_distrib,Fintype.sum_unique,sub_mul,sum_sub_distrib]
  exact le_of_eq (by ring)

theorem implication_iff :
    Implication g a f ↔ ∃ (l : ℝ) (u : I → ℝ), 0 ≤ l ∧
      ∀ x, f x ≤ l * a x + charge univ u g x := by
  refine ⟨Implication.prices,?_⟩
  rintro ⟨l,u,hl,hx⟩ w hw hh ha
  have hu : mean w f ≤ mean w (l • a + charge univ u g) := mean_mono hw hx
  rw [mean_add,mean_scale,mean_charge] at hu
  simp only [hh,mul_zero,sum_const_zero,add_zero] at hu
  exact hu.trans (mul_nonpos_of_nonneg_of_nonpos hl ha)

end

end Mettapedia.Combinatorics.WitnessRigidity.LinearBudget
