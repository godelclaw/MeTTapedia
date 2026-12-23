import Mettapedia.Computability.PNP.PNPv13JointPhase

/-!
# The margin equations are literal conditional probabilities
-/

noncomputable section
namespace Mettapedia.Computability.PNP.V13Joint

open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open scoped Classical
set_option autoImplicit false

variable {Ω : Type*} [Fintype Ω] {μ : V13FiniteLaw Ω} {A B : Ω → Prop}
variable {Γ : V13FiniteCoupling Ω}

structure Margins (μ : V13FiniteLaw Ω) (A B : Ω → Prop) (Γ : V13FiniteCoupling Ω) : Prop where
  left : ∀ S, Γ.leftProbability S = μ.conditionalProbability S A
  right : ∀ S, Γ.rightProbability S = μ.conditionalProbability S B

theorem margins_iff : Margins μ A B Γ ↔ Joint (phase μ A) (phase μ B) (flatten Γ) := by
  constructor
  · intro h
    refine ⟨(flat_law Γ).nn,?_,?_⟩
    · intro x
      have hh := h.left (· = x)
      rw [V13FiniteCoupling.leftProbability, probability, mean,Fintype.sum_prod_type,
        sum_comm] at hh
      simpa [bit,phase,mul_ite] using hh
    · intro y
      have hh := h.right (· = y)
      rw [V13FiniteCoupling.rightProbability, probability, mean,Fintype.sum_prod_type] at hh
      simpa [bit,phase,mul_ite] using hh
  · intro h
    constructor
    · intro S
      rw [V13FiniteCoupling.leftProbability,probability,← phase_mean]
      exact h.left (bit S)
    · intro S
      rw [V13FiniteCoupling.rightProbability,probability,← phase_mean]
      exact h.right (bit S)

theorem defined_of_full (h : μ.conditionalProbability (fun _ => True) A = 1) :
    μ.conditionDefined A := by
  have hn : 0 ≤ μ.probability A := sum_nonneg fun x _ => μ.mass_nonnegative x
  apply lt_of_le_of_ne hn
  intro he
  rw [V13FiniteLaw.conditionalProbability, ← he,div_zero] at h
  exact zero_ne_one h

theorem Margins.defined (h : Margins μ A B Γ) :
    μ.conditionDefined A ∧ μ.conditionDefined B := by
  have ht := (flat_law Γ).total
  constructor
  · apply defined_of_full
    rw [← h.left,V13FiniteCoupling.leftProbability,probability]
    simpa [mean,bit] using ht
  · apply defined_of_full
    rw [← h.right,V13FiniteCoupling.rightProbability,probability]
    simpa [mean,bit] using ht

def asCoupling (π : Ω × Ω → ℝ) (hp : Law π) : V13FiniteCoupling Ω where
  mass x y := π (x,y)
  mass_nonnegative x y := hp.nn _
  mass_sum_one := by simpa [Fintype.sum_prod_type] using hp.total

theorem exists_iff {P : (Ω × Ω → ℝ) → Prop} (ha : μ.conditionDefined A) :
    (∃ Γ, Margins μ A B Γ ∧ P (flatten Γ)) ↔
    (∃ π, Joint (phase μ A) (phase μ B) π ∧ P π) := by
  constructor
  · rintro ⟨Γ,h,hp⟩
    exact ⟨_,margins_iff.mp h,hp⟩
  rintro ⟨π,h,hp⟩
  exact ⟨asCoupling π (h.law (phase_law ha)),margins_iff.mpr h,hp⟩

end Mettapedia.Computability.PNP.V13Joint
