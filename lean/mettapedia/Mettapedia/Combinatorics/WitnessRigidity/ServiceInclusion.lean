import Mettapedia.Combinatorics.WitnessRigidity.ServiceIsolation

/-!
# Larger filters can worsen simultaneous isolation even when both lists are valid
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling Isolation
open scoped Classical BigOperators

noncomputable section


theorem inclusion_fails :
    ∃ (R : Bool → Fin 3 → Prop) (F H : Bool → Finset (Fin 3)),
      (∀ x, ∃ y, R x y) ∧ Valid R F ∧ Valid R H ∧ (∀ z, F z ⊆ H z) ∧
      ¬ successes R F ≤ successes R H ∧ ListImproves R H F 1 := by
  let R (x : Bool) (y : Fin 3) := if x then y ≠ 2 else y = 2
  let F (z : Bool) : Finset (Fin 3) := if z then {1} else {0,2}
  let H (z : Bool) : Finset (Fin 3) := if z then {0,1} else {0,2}
  have hf (x : Bool) : successes R F x x := by
    cases x <;> simp [successes,Success,F,R,ExistsUnique,Fin.forall_fin_succ]
  have hh (x z : Bool) : successes R H x z ↔ z = false := by
    cases x <;> cases z <;>
      simp [successes,Success,H,R,ExistsUnique,Fin.forall_fin_succ]
  refine ⟨R,F,H,?_,fun x _ => ⟨x,hf x⟩,fun x _ => ⟨false,(hh x false).mpr rfl⟩,
    ?_,fun h => Bool.noConfusion ((hh true true).mp (h _ _ (hf true))),?_⟩
  · intro x
    cases x with
    | false => exact ⟨2,rfl⟩
    | true => exact ⟨0,by decide⟩
  · intro z
    cases z <;> simp [F,H]
  refine ⟨univ,fun v => ?_⟩
  have he : access ask (offers (successes R H)) univ = {false} := by
    ext z
    simp [mem_access,offered,hh]
  have hs : v ⊆ access ask (offers (successes R F)) v :=
    fun x hx => mem_access.mpr ⟨x,hx,offered.mpr (hf x)⟩
  have hl : (v.card : ℚ) ≤ (access ask (offers (successes R F)) v).card :=
    Nat.cast_le.mpr (card_le_card hs)
  rw [loss,loss,he]
  norm_num
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
