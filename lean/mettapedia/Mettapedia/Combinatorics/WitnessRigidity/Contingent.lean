import Mettapedia.Combinatorics.WitnessRigidity.Disclosure

/-!
# Shared strategies for contingent construction

A strategy may finish now, or offer an action and continue from the
reported outcome. The hidden transition can be nondeterministic. An
action must be enabled in *every* remaining world, and every possible
outcome must be handled. The rank bounds the number of actions on a run.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent

universe u v w z

structure System (X : Type u) (A : Type v) (O : Type w) (W : Type z) where
  accept : X → W → Prop
  step : X → A → O → X → Prop

inductive Plan (A : Type v) (O : Type w) (W : Type z) : ℕ → Type (max v w z) where
  | finish {n} (answer : W) : Plan A O W n
  | move {n} (action : A) (next : O → Plan A O W n) : Plan A O W (n+1)

variable {X A O W : Type*} {n : ℕ}

namespace System

variable (M : System X A O W)

def enabled (x : X) (a : A) := ∃ o y, M.step x a o y

/-- All successor states consistent with the transmitted report. -/
def post (s : Set X) (a : A) (o : O) : Set X := {y | ∃ x ∈ s, M.step x a o y}

theorem post_mono {s t : Set X} (sub : s ⊆ t) (a : A) (o : O) :
    M.post s a o ⊆ M.post t a o := by
  rintro y ⟨x,hx,h⟩
  exact ⟨x,sub hx,h⟩

/-- Pathwise semantics. A dead end is a failure even if all of its
zero possible replies would be handled. -/
def safe : {n : ℕ} → Plan A O W n → X → Prop
  | _, .finish w, x => M.accept x w
  | _, .move a next, x => M.enabled x a ∧
      ∀ o y, M.step x a o y → safe (next o) y

def solves (s : Set X) (p : Plan A O W n) := ∀ x ∈ s, M.safe p x

def wins (s : Set X) (n : ℕ) := ∃ p : Plan A O W n, M.solves s p

theorem wins_iff_shared (s : Set X) (n : ℕ) :
    M.wins s n ↔ (Disclosure.shared
      (fun x (p : Plan A O W n) => M.safe p x) s).Nonempty := Iff.rfl

theorem wins_down {s t : Set X} (sub : s ⊆ t) (h : M.wins t n) : M.wins s n :=
  let ⟨p,hp⟩ := h
  ⟨p,fun x hx => hp x (sub hx)⟩

theorem solves_move (s : Set X) (a : A) (next : O → Plan A O W n) :
    M.solves s (.move a next) ↔
      (∀ x ∈ s, M.enabled x a) ∧ ∀ o, M.solves (M.post s a o) (next o) := by
  simp only [solves,safe]
  constructor
  · intro h
    refine ⟨fun x hx => (h x hx).1,?_⟩
    rintro o y ⟨x,hx,hs⟩
    exact (h x hx).2 o y hs
  · exact fun ⟨he,h⟩ x hx => ⟨he x hx,fun o y hy => h o y ⟨x,hx,hy⟩⟩

theorem zero (s : Set X) : M.wins s 0 ↔ ∃ w, ∀ x ∈ s, M.accept x w := by
  constructor
  · rintro ⟨p,h⟩
    cases p with
    | finish w => exact ⟨w,fun x hx => by simpa [safe] using h x hx⟩
  · rintro ⟨w,h⟩
    exact ⟨.finish w,fun x hx => by simpa [safe] using h x hx⟩

/-- Backward induction on sets of possible worlds. The continuation may
depend on the report. It may not depend on the actual successor. -/
theorem succ (s : Set X) (n : ℕ) :
    M.wins s (n+1) ↔ M.wins s 0 ∨
      ∃ a, (∀ x ∈ s, M.enabled x a) ∧ ∀ o, M.wins (M.post s a o) n := by
  constructor
  · rintro ⟨p,h⟩
    cases p with
    | finish w => exact .inl ((M.zero s).mpr ⟨w,fun x hx => by simpa [safe] using h x hx⟩)
    | move a next =>
      obtain ⟨he,hc⟩ := (M.solves_move ..).mp h
      exact .inr ⟨a,he,fun o => ⟨next o,hc o⟩⟩
  · rintro (h | ⟨a,he,h⟩)
    · obtain ⟨w,hw⟩ := (M.zero s).mp h
      exact ⟨.finish w,fun x hx => by simpa [safe] using hw x hx⟩
    · choose next hn using h
      exact ⟨.move a next,(M.solves_move ..).mpr ⟨he,hn⟩⟩

theorem extend (s : Set X) {k : ℕ} (le : n ≤ k) (h : M.wins s n) : M.wins s k := by
  induction n generalizing k s with
  | zero =>
    cases k with
    | zero => exact h
    | succ k => exact (M.succ s k).mpr (.inl h)
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [M.succ] at h ⊢
      exact h.imp_right fun ⟨a,he,hc⟩ => ⟨a,he,fun o => ih _ (by omega) (hc o)⟩

/-- The extra label can choose a contingent strategy for an entire group.
Its future actions are then functions of the reports alone. -/
def uses (s : Set X) (n r : ℕ) :=
  ∃ e : X → Fin r, ∃ d : Fin r → Plan A O W n, ∀ x ∈ s, M.safe (d (e x)) x

theorem uses_iff (s : Set X) (n r : ℕ) :
    M.uses s n r ↔ ∃ e : X → Fin r, ∀ i, M.wins {x ∈ s | e x = i} n := by
  constructor
  · rintro ⟨e,d,h⟩
    refine ⟨e,fun i => ⟨d i,?_⟩⟩
    rintro x ⟨hx,e'⟩
    exact e' ▸ h x hx
  · rintro ⟨e,h⟩
    choose d hd using h
    exact ⟨e,d,fun x hx => hd _ _ ⟨hx,rfl⟩⟩

end System
end Mettapedia.Combinatorics.WitnessRigidity.Contingent
