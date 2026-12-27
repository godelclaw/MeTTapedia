import Mettapedia.Computability.PNP.PNPv13JointNecessity

/-!
# Deterministic conditional couplings from symmetries of a finite law
-/

noncomputable section
namespace Mettapedia.Computability.PNP.V13Support

open Finset V13Joint Mettapedia.Combinatorics.WitnessRigidity.JointTest
open scoped Classical
set_option autoImplicit false

variable {m t : ℕ}

variable {Ω : Type*} [Fintype Ω] {μ : V13FiniteLaw Ω} {A B : Ω → Prop}
variable {Γ : V13FiniteCoupling Ω} {e : Ω ≃ Ω}

def aligned (e : Ω ≃ Ω) (Γ : V13FiniteCoupling Ω) :=
  ∀ x y, 0 < Γ.mass x y → y = e x

theorem symmetry (hm : ∀ x, μ.mass (e x) = μ.mass x)
    (h : ∀ x, B (e x) ↔ A x) : μ.probability B = μ.probability A := by
  simp only [V13FiniteLaw.probability,sum_filter]
  rw [← Equiv.sum_comp e (fun x => if B x then μ.mass x else 0)]
  simp_rw [h,hm]

theorem graph (ha : μ.conditionDefined A)
    (hm : ∀ x, μ.mass (e x) = μ.mass x) (h : ∀ x, B (e x) ↔ A x) :
    ∃ Γ, Margins μ A B Γ ∧ aligned e Γ := by
  let π := fun z : Ω × Ω => if z.2 = e z.1 then phase μ A z.1 else 0
  have hp := phase_law ha
  have hh : Joint (phase μ A) (phase μ B) π := by
    refine ⟨?_,?_,?_⟩
    · intro z
      unfold π
      split
      · exact hp.nn _
      exact le_rfl
    · intro x
      simp [π]
    · intro y
      obtain ⟨x,rfl⟩ := e.surjective y
      have he : phase μ B (e x) = phase μ A x := by
        rw [phase_formula,phase_formula,hm,symmetry hm h]
        simp only [h]
      simp [π,he]
  refine ⟨asCoupling _ (hh.law hp),margins_iff.mpr hh,?_⟩
  intro x y hy
  by_contra hn
  change 0 < π (x,y) at hy
  simp [π,hn] at hy

theorem aligned.prob (h : aligned e Γ) (hl : Margins μ A B Γ) (S : Ω → Ω → Prop) :
    Γ.probability S = μ.conditionalProbability (fun x => S x (e x)) A := by
  rw [← hl.left,V13FiniteCoupling.leftProbability,probability,probability]
  apply Mettapedia.Combinatorics.WitnessRigidity.KernelLift.mean_eq (flat_law Γ).nn
  rintro ⟨x,y⟩ hp
  simp [bit,h x y hp]

theorem aligned.avoids (h : aligned e Γ) (S : Ω → Ω → Prop)
    (hs : ∀ x, ¬ S x (e x)) : Γ.probability S = 0 := by
  rw [← exclude_iff,exclude_support]
  rintro x y hp
  rw [h x y hp]
  exact hs x

theorem aligned.condition (h : aligned e Γ) (hl : Margins μ A B Γ)
    {C : Ω → Ω → Prop} (hc : Γ.conditionDefined C) (S : Ω → Ω → Prop) :
    μ.conditionDefined (fun x => C x (e x) ∧ A x) ∧
    Γ.conditionalProbability S C =
      μ.conditionalProbability (fun x => S x (e x)) (fun x => C x (e x) ∧ A x) := by
  have ha := hl.defined.1
  unfold V13FiniteCoupling.conditionDefined at hc
  rw [h.prob hl,V13FiniteLaw.conditionalProbability] at hc
  refine ⟨by simpa only [zero_mul,V13FiniteLaw.conditionDefined] using (lt_div_iff₀ ha).mp hc,?_⟩
  rw [V13FiniteCoupling.conditionalProbability,h.prob hl,h.prob hl,
    V13FiniteLaw.conditionalProbability,V13FiniteLaw.conditionalProbability,
    div_div_div_cancel_right₀ (ne_of_gt ha)]
  simp [V13FiniteLaw.conditionalProbability,and_assoc]

theorem aligned.zero (h : aligned e Γ) (S C : Ω → Ω → Prop)
    (hs : ∀ x, ¬ S x (e x)) :
    Γ.conditionalProbability S C = 0 := by
  rw [V13FiniteCoupling.conditionalProbability,h.avoids _ (fun x hx => hs x hx.1),zero_div]

end Mettapedia.Computability.PNP.V13Support
