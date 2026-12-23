import Mettapedia.Combinatorics.WitnessRigidity.Contingent

/-!
# Dual certificates for failure of a shared plan

At each action the certificate either identifies a disabled move or
selects a report and a continuation certificate. At every node, every
immediate answer has to fail somewhere. Different answers can fail in
different worlds. Hidden states need not be disclosed to a strategy.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent

universe u v

/-- Only one reply per action is needed to certify impossibility. -/
def Counter (A : Type u) (O : Type v) : ℕ → Type (max u v)
  | 0 => PUnit
  | n+1 => A → Option (O × Counter A O n)

variable {X A O W : Type*} {n : ℕ}

namespace System

variable (M : System X A O W)

def rejects (s : Set X) := ∀ w, ∃ x ∈ s, ¬ M.accept x w

theorem rejects_iff (s : Set X) : M.rejects s ↔ ¬ M.wins s 0 := by
  rw [M.zero]
  simp [rejects]

theorem rejects_up {s t : Set X} (sub : s ⊆ t) (h : M.rejects s) : M.rejects t := by
  intro w
  obtain ⟨x,hx,no⟩ := h w
  exact ⟨x,sub hx,no⟩

/-- The certificate is checked at the population reached by the chosen
reports, so every path is required to remain consistent. -/
def valid : (n : ℕ) → Set X → Counter A O n → Prop
  | 0, s, _ => M.rejects s
  | n+1, s, c => M.rejects s ∧ ∀ a,
    match (show A → Option (O × Counter A O n) from c) a with
    | none => ∃ x ∈ s, ¬ M.enabled x a
    | some (o,d) => valid n (M.post s a o) d

theorem valid_up {s t : Set X} {c : Counter A O n} (sub : s ⊆ t) (h : M.valid n s c) :
    M.valid n t c := by
  induction n generalizing s t with
  | zero =>
    rw [valid] at h ⊢
    exact M.rejects_up sub h
  | succ n ih =>
    rw [valid] at h ⊢
    refine ⟨M.rejects_up sub h.1,fun a => ?_⟩
    have ha := h.2 a
    split at ha
    · rename_i e
      obtain ⟨x,hx,no⟩ := ha
      exact ⟨x,sub hx,no⟩
    · rename_i o d e
      exact ih (M.post_mono sub a o) ha

theorem sound (s : Set X) (c : Counter A O n) (h : M.valid n s c) : ¬ M.wins s n := by
  induction n generalizing s with
  | zero => rw [valid] at h; exact (M.rejects_iff s).mp h
  | succ n ih =>
    rw [valid] at h
    rw [M.succ]
    rintro (done | ⟨a,ok,next⟩)
    · exact (M.rejects_iff _).mp h.1 done
    · have ha := h.2 a
      split at ha
      · obtain ⟨x,hx,no⟩ := ha
        exact no (ok _ hx)
      · exact ih _ _ ha (next _)

/-- Finite-horizon determinacy on populations. No finiteness hypothesis
on states, actions, reports, or terminal witnesses is needed. -/
theorem dual (s : Set X) (n : ℕ) : ¬ M.wins s n ↔ ∃ c, M.valid n s c := by
  classical
  refine ⟨?_,fun ⟨c,h⟩ => M.sound _ c h⟩
  induction n generalizing s with
  | zero => exact fun no => ⟨PUnit.unit,(M.rejects_iff _).mpr no⟩
  | succ n ih =>
    intro h
    rw [M.succ,not_or] at h
    have replies : ∀ a, ∃ r : Option (O × Counter A O n),
        match r with
        | none => ∃ x ∈ s, ¬ M.enabled x a
        | some (o,d) => M.valid n (M.post s a o) d := by
      intro a
      by_cases good : ∀ x ∈ s, M.enabled x a
      · have fail : ¬ ∀ o, M.wins (M.post s a o) n := fun all => h.2 ⟨a,good,all⟩
        obtain ⟨o,no⟩ := not_forall.mp fail
        obtain ⟨d,hd⟩ := ih _ no
        exact ⟨some (o,d),hd⟩
      · push Not at good
        exact ⟨none,good⟩
    choose c hc using replies
    exact ⟨c,⟨(M.rejects_iff _).mpr h.1,hc⟩⟩

end System
end Mettapedia.Combinatorics.WitnessRigidity.Contingent
