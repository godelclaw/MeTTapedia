import Mettapedia.Combinatorics.WitnessRigidity.ServiceInclusion

/-!
# What a strict decrease measures at integral capacity
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z : Type*} [Fintype X] [Fintype Z] {n m : ℕ}
variable {R S : X → Z → Prop} {r : X → ℚ} {w : Z → ℚ} {P : X → Z → ℚ} {k : ℚ}

theorem compare_losses (k : ℕ) (u v : Finset X) :
    loss ask (offers S) k v < loss ask (offers R) k u ↔
      v.card + (access ask (offers R) u).card*k <
        u.card + (access ask (offers S) v).card*k := by
  rw [loss,loss,sub_lt_sub_iff,mul_comm (k : ℚ),mul_comm (k : ℚ)]
  exact_mod_cast Iff.rfl

theorem better_shortfall (R S : X → Z → Prop) (k : ℕ) :
    Better R S k ↔ ∃ b, Shortfall ask (offers S) k b ∧ ¬Shortfall ask (offers R) k b := by
  simp only [Better,compare_losses,Shortfall,not_forall,not_le]
  constructor
  · rintro ⟨u,h⟩
    have hh := h ∅
    simp [show access ask (offers S) ∅ = ∅ by simp [access]] at hh
    refine ⟨u.card - (access ask (offers R) u).card*k - 1,?_,u,by omega⟩
    intro v
    specialize h v
    omega
  rintro ⟨b,h,u,hu⟩
  refine ⟨u,fun v => ?_⟩
  specialize h v
  omega

theorem better_repair (R S : X → Z → Prop) (k : ℕ)
    (hc : Fintype.card X ≤ Fintype.card Z*k) :
    Better R S k ↔ ∃ b, CanRepair ask (offers S) k b ∧ ¬CanRepair ask (offers R) k b := by
  simp only [better_shortfall,CanRepair,repair_iff,hc,true_and]

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
