import Mettapedia.Combinatorics.WitnessRigidity.ResidualMemoryClosed

/-!
# Programs that branch only on essential bits
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
open Finset CrossRead SkipProgram
open scoped Classical

noncomputable section

variable {I Q : Type*} {M : Machine I Q} {q : Q} {x y z : Bits I}
variable {t u b : ℕ} {i j : I} {d : Bool} {f g : Test I} {S : Set (Test I)}

variable {P : Machine I S} {e : S}

structure Reduced (P : Machine I S) : Prop where
  stop : ∀ {e}, P.query e = none → Flat e.val
  final : ∀ {e}, P.final e ↔ ∀ x, e.val x
  ask : ∀ {e i}, P.query e = some i →
    Essential e.val i ∧ ∀ d, (P.next e d).val = fixBit e.val i d

theorem Closed.program (h : Closed S) (root : S) :
    ∃ P : Machine I S, Reduced P ∧ P.start = root := by
  have ha (e : S) : ∃ (q : Option I) (n : Bool → S),
      (q = none → Flat e.val) ∧ ∀ i, q = some i →
        Essential e.val i ∧ ∀ d, (n d).val = fixBit e.val i d := by
    by_cases hf : Flat e.val
    · exact ⟨none,fun _ => e,fun _ => hf,fun _ h => by contradiction⟩
    obtain ⟨i,hi,he⟩ := h e.val e.property hf
    refine ⟨some i,fun d => ⟨_,he d⟩,fun h => by contradiction,?_⟩
    rintro j hj
    obtain rfl := Option.some.inj hj
    exact ⟨hi,fun _ => rfl⟩
  choose q n hq using ha
  exact ⟨⟨q,n,root,fun e => ∀ x, e.val x⟩,
    ⟨fun {e} => (hq e).1,fun {_} => Iff.rfl,fun {e i} => (hq e).2 i⟩,rfl⟩

theorem Reduced.step_eq (h : Reduced P) (x : Bits I) (e : S) :
    (step P x e).val x = e.val x := by
  cases hq : P.query e with
  | none => simp [step,hq]
  | some i => simp [step,hq,(h.ask hq).2,fixBit]

theorem Reduced.eval (h : Reduced P) (x : Bits I) (t : ℕ) :
    (atState P x t).val x = P.start.val x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show atState P x (t+1) = step P x (atState P x t) by
      exact Function.iterate_succ_apply' ..,h.step_eq,ih]

end

end Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
