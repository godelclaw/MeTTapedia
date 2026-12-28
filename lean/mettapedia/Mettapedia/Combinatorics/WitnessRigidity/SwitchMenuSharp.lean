import Mettapedia.Combinatorics.WitnessRigidity.SwitchMenuExact

/-!
# The universal bound in terms of the number of answers cannot be lowered
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchMenu
open Finset InversionBatches SharedNot
open scoped Classical

variable {A B T J : Type*}

noncomputable section

variable [Fintype A] [Fintype B] {u : T → A} {v : T → B}
    {x y : Finset A × Finset B} {w : Option (Option T)} {n k : ℕ}
variable [Nonempty A] [Nonempty B]

theorem symmetric (A : Type*) [Fintype A] [Nonempty A] {e : Label A → J → Bool}
    [Fintype J] (he : Code e) :
    (∀ x, ∃ w, Valid (id : A → A) id x w) ∧
    Verifies (input A A) e (Valid id id) 1 ∧
    (∀ k, Selects (input A A) e (Valid id id) k ↔
      phasesNeeded (Fintype.card (Label A)) ≤ 2^k) := by
  obtain ⟨h,hv,hs⟩ := separation he (Function.surjective_id (α := A)) Function.surjective_id
  refine ⟨h,hv,fun k => ?_⟩
  rw [hs k,phasesNeeded,Fintype.card_option,Fintype.card_option]
  have hp := Fintype.card_pos (α := A)
  split <;> first | omega | split <;> omega

/-- At each alphabet size q ≥ 3 there is a total finite Boolean relation
attaining the universal budget with one wire per possible answer. -/
theorem sharp (q : ℕ) (hq : 3 ≤ q) :
    ∃ (X W : Type) (_fx : Fintype X) (_fw : Fintype W) (S : Pool X)
        (e : W → W → Bool) (R : X → W → Prop),
      Fintype.card W = q ∧ Code e ∧ (∀ x, ∃ w, R x w) ∧ Verifies S e R 1 ∧
      ∀ k, Selects S e R k ↔ 2*q-3 ≤ 2^k := by
  let A := Fin (q-2)
  have : NeZero (q-2) := ⟨by omega⟩
  have hc : Fintype.card (Label A) = q := by
    simp only [A,Label,Fintype.card_option,Fintype.card_fin];omega
  obtain ⟨hh,hv,hs⟩ := symmetric A code
  refine ⟨Cube A A,Label A,inferInstance,inferInstance,input A A,unitCode,
    Valid id id,hc,code,hh,hv,?_⟩
  intro k
  rw [hs,hc,phasesNeeded,ite_eq_right (by omega),ite_eq_right (by omega)]

end

end Mettapedia.Combinatorics.WitnessRigidity.SwitchMenu
