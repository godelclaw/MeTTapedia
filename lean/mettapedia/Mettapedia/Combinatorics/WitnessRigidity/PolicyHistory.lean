import Mettapedia.Combinatorics.WitnessRigidity.PolicyTransfer

/-!
# A linear description of the entire set of successful strategies

A history consists of public action and report pairs. An offered action
must admit a complete successful strategy, including at the reports
outside the indicated history. With that guard, one history followed by
one answer or one action suffices to detect every failure of transfer.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent

variable {X Y A O W : Type*} {n : ℕ}

namespace System

variable (M : System X A O W)

def allows : Set X → ℕ → List (A × O) → W ⊕ A → Prop
  | s, _, [], .inl w => ∀ x ∈ s, M.accept x w
  | s, b, [], .inr a => M.usable s b a
  | _, 0, _ :: _, _ => False
  | s, b+1, (a,o) :: h, e => M.usable s (b+1) a ∧ allows (M.post s a o) b h e

theorem length_le {s : Set X} {h : List (A × O)} {e : W ⊕ A}
    (ok : M.allows s n h e) : h.length ≤ n := by
  induction h generalizing s n with
  | nil => simp
  | cons p h ih =>
    cases n with
    | zero => simp [allows] at ok
    | succ n =>
      rw [allows] at ok
      exact Nat.succ_le_succ (ih ok.2)

end System

namespace Policy

variable {M : System X A O W} {N : System Y A O W} {s : Set X} {t : Set Y}

theorem history (tr : transfer M s N t n) (h : List (A × O)) (e : W ⊕ A) :
    M.allows s n h e → N.allows t n h e := by
  induction h generalizing n s t with
  | nil =>
    cases e with
    | inl w => simpa only [System.allows] using finish tr w
    | inr a => simpa only [System.allows] using action tr a
  | cons p h ih =>
    cases n with
    | zero => simp [System.allows]
    | succ n =>
      rw [System.allows,System.allows]
      exact fun ⟨ok,tail⟩ => ⟨action tr _ ok,ih (branch tr ok _) tail⟩

theorem transfer_iff :
    transfer M s N t n ↔ ∀ h e, M.allows s n h e → N.allows t n h e := by
  refine ⟨fun h => history h,?_⟩
  induction n generalizing s t with
  | zero =>
    intro sim q ok
    cases q with
    | finish w => exact sim [] (.inl w) ok
  | succ n ih =>
    intro sim
    rw [succ]
    refine ⟨fun w => sim [] (.inl w),fun a ok => ?_⟩
    have ready : N.usable t (n+1) a := sim [] (.inr a) ok
    refine ⟨((N.usable_succ ..).mp ready).1,fun o => ih ?_⟩
    intro h e tail
    exact (show N.usable t (n+1) a ∧ N.allows (N.post t a o) n h e from
      sim ((a,o)::h) e ⟨ok,tail⟩).2

theorem separates (no : ¬ transfer M s N t n) :
    ∃ h e, h.length ≤ n ∧ M.allows s n h e ∧ ¬ N.allows t n h e := by
  rw [transfer_iff] at no
  push Not at no
  obtain ⟨h,e,yes,bad⟩ := no
  exact ⟨h,e,M.length_le yes,yes,bad⟩

end Policy
end Mettapedia.Combinatorics.WitnessRigidity.Contingent
