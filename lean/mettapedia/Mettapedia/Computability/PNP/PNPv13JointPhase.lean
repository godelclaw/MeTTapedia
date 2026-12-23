import Mettapedia.Computability.PNP.PNPv13FaithfulM4Spec
import Mettapedia.Combinatorics.WitnessRigidity.JointTestCriterion

/-!
# Conditional laws and couplings in the v13 finite ensemble
-/

noncomputable section
namespace Mettapedia.Computability.PNP.V13Joint

open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open scoped Classical
set_option autoImplicit false

variable {Ω : Type*} [Fintype Ω] {μ : V13FiniteLaw Ω} {A B : Ω → Prop}
variable {Γ : V13FiniteCoupling Ω}

/-- A side of the comparison at one target coordinate. -/
def phase (μ : V13FiniteLaw Ω) (A : Ω → Prop) (x : Ω) :=
  μ.conditionalProbability (· = x) A

theorem phase_formula (μ : V13FiniteLaw Ω) (A : Ω → Prop) (x : Ω) :
    phase μ A x = if A x then μ.mass x / μ.probability A else 0 := by
  unfold phase V13FiniteLaw.conditionalProbability
  by_cases h : A x
  · have he : (fun y => y = x ∧ A y) = (· = x) := by
      ext y
      by_cases hy : y = x <;> simp [hy,h]
    rw [he]
    simp [V13FiniteLaw.probability,h,sum_filter]
  have he : (fun y => y = x ∧ A y) = (fun _ => False) := by
    ext y
    by_cases hy : y = x <;> simp [hy,h]
  rw [he]
  simp [V13FiniteLaw.probability,h,sum_filter]

theorem phase_mean (μ : V13FiniteLaw Ω) (A S : Ω → Prop) :
    mean (phase μ A) (bit S) = μ.conditionalProbability S A := by
  unfold mean V13FiniteLaw.conditionalProbability
  conv => rhs; arg 1; unfold V13FiniteLaw.probability
  rw [sum_filter,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro x _
  by_cases ha : A x <;> by_cases hs : S x <;>
    simp [phase_formula,bit,ha,hs,div_eq_mul_inv]

theorem phase_law (ha : μ.conditionDefined A) : Law (phase μ A) := by
  constructor
  · intro x
    rw [phase_formula]
    split
    · exact div_nonneg (μ.mass_nonnegative _) (le_of_lt ha)
    exact le_rfl
  have he := phase_mean μ A (fun _ => True)
  have he' : (fun x => True ∧ A x) = A := by ext; simp
  rw [V13FiniteLaw.conditionalProbability,he',div_self (ne_of_gt ha)] at he
  simpa [mean,bit] using he

def flatten (Γ : V13FiniteCoupling Ω) (z : Ω × Ω) := Γ.mass z.1 z.2

theorem flat_law (Γ : V13FiniteCoupling Ω) : Law (flatten Γ) := by
  refine ⟨fun z => Γ.mass_nonnegative z.1 z.2,?_⟩
  rw [Fintype.sum_prod_type]
  exact Γ.mass_sum_one

theorem probability (Γ : V13FiniteCoupling Ω) (S : Ω → Ω → Prop) :
    Γ.probability S = mean (flatten Γ) (bit fun z => S z.1 z.2) := by
  unfold mean V13FiniteCoupling.probability
  rw [Fintype.sum_prod_type]
  simp [sum_filter,flatten,bit,mul_ite]

end Mettapedia.Computability.PNP.V13Joint
