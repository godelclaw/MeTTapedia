import Mettapedia.Combinatorics.WitnessRigidity.LinearBudgetSigned

/-!
# Universal budget transfer along a finite list of preserved statistics
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LinearBudget
open Finset JointTest
open scoped Classical

variable {I X : Type*} [Fintype X]

noncomputable section

variable {Y : Type*} [Fintype Y]

/-- Every pair with matching statistics transfers the upper budget.
To require equal mass include the constant statistic. -/
def Transfers (A : I → X → ℝ) (B : I → Y → ℝ) (f : X → ℝ) (g : Y → ℝ) :=
  ∀ (p : X → ℝ) (q : Y → ℝ), (∀ x, 0 ≤ p x) → (∀ y, 0 ≤ q y) →
    (∀ i, mean p (A i) = mean q (B i)) → mean p f ≤ 0 → mean q g ≤ 0

def Certificate [Fintype I] (A : I → X → ℝ) (B : I → Y → ℝ) (f : X → ℝ) (g : Y → ℝ) :=
  ∃ (l : ℝ) (u : I → ℝ), 0 ≤ l ∧
    (∀ x, charge univ u A x ≤ l * f x) ∧ ∀ y, g y ≤ charge univ u B y

theorem mean_empty (p : X → ℝ) : mean p 0 = 0 := by simp [mean]

theorem on_sum (p : X ⊕ Y → ℝ) (a : X → ℝ) (b : Y → ℝ) :
    mean p (Sum.elim a b) = mean (p ∘ Sum.inl) a + mean (p ∘ Sum.inr) b := by
  simp [mean,Fintype.sum_sum_type]

variable [Fintype I] {A : I → X → ℝ} {B : I → Y → ℝ} {f : X → ℝ} {g : Y → ℝ}

theorem Transfers.certificate (h : Transfers A B f g) : Certificate A B f g := by
  let G := fun i => Sum.elim (-A i) (B i)
  have he : Implication G (Sum.elim f 0) (Sum.elim 0 g) := by
    intro w hw hh ha
    rw [on_sum] at ha ⊢
    rw [mean_empty,add_zero] at ha
    rw [mean_empty,zero_add]
    apply h (w ∘ Sum.inl) (w ∘ Sum.inr) (fun x => hw _) (fun y => hw _) _ ha
    intro i
    have hu := hh i
    rw [show G i = Sum.elim (-A i) (B i) by rfl,on_sum] at hu
    have hn (p : X → ℝ) : mean p (-A i) = -mean p (A i) := by
      simp [mean,mul_neg,sum_neg_distrib]
    rw [hn] at hu
    linarith
  obtain ⟨l,u,hl,hh⟩ := he.prices
  refine ⟨l,u,hl,?_,?_⟩
  · intro x
    have hc := hh (.inl x)
    simp only [charge,G,Sum.elim_inl,Pi.zero_apply,Pi.neg_apply,mul_neg,sum_neg_distrib] at hc
    unfold charge
    linarith
  · intro y
    simpa [G,charge] using hh (.inr y)

theorem transfer_iff : Transfers A B f g ↔ Certificate A B f g := by
  refine ⟨Transfers.certificate,?_⟩
  rintro ⟨l,u,hl,hu,hv⟩ p q hp hq he hh
  have hh₀ : mean p (charge univ u A) ≤ mean p (l • f) := mean_mono hp hu
  have hh₁ : mean q g ≤ mean q (charge univ u B) := mean_mono hq hv
  rw [mean_charge,mean_scale] at hh₀
  rw [mean_charge] at hh₁
  simp_rw [he] at hh₀
  exact hh₁.trans (hh₀.trans (mul_nonpos_of_nonneg_of_nonpos hl hh))

end

end Mettapedia.Combinatorics.WitnessRigidity.LinearBudget
