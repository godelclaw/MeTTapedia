import Mettapedia.Combinatorics.WitnessRigidity.SpliceSpan

/-!
# Testing additive identities on deterministic responses
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
open Finset
open scoped Classical BigOperators

noncomputable section

variable {I C Z E : Type*} [Fintype Z] [AddCommGroup E]
variable {D : (I → C) → (I → Z) → E} {i : I} {S : Finset I}

variable [Fintype I] [Fintype C] [Nonempty C] [Nonempty Z]
variable {M N : (I → Z) → I → C}

def contract (M : (I → Z) → I → C) : ((I → C) → (I → Z) → E) →+ E where
  toFun D := ∑ x, D (M x) x
  map_zero' := by simp
  map_add' _ _ := by simp [sum_add_distrib]

omit [Fintype C] [Nonempty C] [Nonempty Z] in
theorem Resolves.response (h : Resolves M) (p : I → C → Z) (e : E) :
    contract M (SpliceMasks.response p e) = e := by
  obtain ⟨x,hx,hu⟩ := h p
  change (∑ y, if FitsMask M y p then e else 0) = e
  rw [sum_eq_single x]
  · simp [hx]
  · exact fun y _ hy => ite_eq_right (fun hf => hy (hu y hf))
  simp

theorem NoSignal.test {A : Type*} [AddCommGroup A] (h : NoSignal D)
    (F G : ((I → C) → (I → Z) → E) →+ A)
    (ht : ∀ p e, F (response p e) = G (response p e)) : F D = G D :=
  h.mem (F.eqLocus G) ht

theorem NoSignal.contract_eq (h : NoSignal D) (hm : Separated M) (hn : Separated N) :
    contract M D = contract N D := by
  apply h.test
  intro p e
  rw [hm.resolves.response,hn.resolves.response]

omit [Fintype I] [Fintype C] [Fintype Z] [Nonempty C] [Nonempty Z] in
theorem const_separated (c : I → C) : Separated (fun _ : I → Z => c) := by
  intro x y he
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  exact ⟨i,hi,rfl⟩

theorem NoSignal.total (h : NoSignal D) (hm : Separated M) (c : I → C) :
    ∑ x, D (M x) x = ∑ x, D c x :=
  h.contract_eq hm (const_separated c)

end

end Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
