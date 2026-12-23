import Mettapedia.Computability.PNP.PNPv13JointMargins

/-!
# Unconditional zeros, conditional comparisons and exact fairness
-/

noncomputable section
namespace Mettapedia.Computability.PNP.V13Joint

open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open scoped Classical
set_option autoImplicit false

variable {Ω : Type*} [Fintype Ω] {μ : V13FiniteLaw Ω} {A B : Ω → Prop}
variable {Γ : V13FiniteCoupling Ω}

def comparison (S C : Ω → Ω → Prop) (b : ℝ) (upper : Bool) : Demand (Ω × Ω) :=
  ⟨fun z => S z.1 z.2,fun z => C z.1 z.2,b,if upper then 1 else -1⟩

def exclude (S : Ω → Ω → Prop) : Demand (Ω × Ω) :=
  comparison S (fun _ _ => True) 0 true

theorem upper_iff (S C : Ω → Ω → Prop) (b : ℝ) :
    (comparison S C b true).Holds (flatten Γ) ↔
      (Γ.conditionDefined C → Γ.conditionalProbability S C ≤ b) := by
  simp only [comparison,Demand.Holds,ite_true,one_mul,sub_nonpos,
    V13FiniteCoupling.conditionDefined,V13FiniteCoupling.conditionalProbability,probability]

theorem lower_iff (S C : Ω → Ω → Prop) (b : ℝ) :
    (comparison S C b false).Holds (flatten Γ) ↔
      (Γ.conditionDefined C → b ≤ Γ.conditionalProbability S C) := by
  simp [comparison,Demand.Holds,V13FiniteCoupling.conditionDefined,
    V13FiniteCoupling.conditionalProbability,probability]

theorem fair_iff (S C : Ω → Ω → Prop) (b : ℝ) :
    (∀ d, (comparison S C b d).Holds (flatten Γ)) ↔
      (Γ.conditionDefined C → Γ.conditionalProbability S C = b) := by
  rw [Bool.forall_bool,lower_iff,upper_iff]
  exact ⟨fun h hc => le_antisymm (h.2 hc) (h.1 hc), fun h =>
    ⟨fun hc => (h hc).ge,fun hc => (h hc).le⟩⟩

theorem exclude_iff (S : Ω → Ω → Prop) :
    (exclude S).Holds (flatten Γ) ↔ Γ.probability S = 0 := by
  have ht : Γ.probability (fun _ _ => True) = 1 := by
    rw [probability]
    simpa [mean,bit] using (flat_law Γ).total
  have hn : 0 ≤ Γ.probability S := by
    rw [probability]
    exact bit_nonneg (flat_law Γ).nn _
  rw [exclude,upper_iff,V13FiniteCoupling.conditionDefined,
    V13FiniteCoupling.conditionalProbability,ht,imp_iff_right one_pos,div_one]
  have hs : (fun x y => S x y ∧ True) = S := by ext; simp
  rw [hs]
  exact ⟨fun h => le_antisymm h hn, fun h => h.le⟩

theorem exclude_support (S : Ω → Ω → Prop) :
    (exclude S).Holds (flatten Γ) ↔ ∀ x y, 0 < Γ.mass x y → ¬ S x y := by
  have he (f : Ω × Ω → Prop) : mean (flatten Γ) (bit f) = 0 ↔
      mean (flatten Γ) (bit f) ≤ 0 :=
    ⟨fun h => h.le, fun h => le_antisymm h (bit_nonneg (flat_law Γ).nn _)⟩
  rw [exclude_iff,probability,he,event_zero (flat_law Γ).nn]
  exact Prod.forall

end Mettapedia.Computability.PNP.V13Joint
