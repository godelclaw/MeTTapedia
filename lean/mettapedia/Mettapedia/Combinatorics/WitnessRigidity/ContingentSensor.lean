import Mettapedia.Combinatorics.WitnessRigidity.ContingentCover

/-!
# An additional observation at every step

A sensor can give any report compatible with the input it receives.
There is no probability distribution. A strategy receives the report
before making its first decision and after every action.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent
open Finset
variable {X A O W C D I : Type*} {n b : ℕ}

def Refines (r : I → C → Prop) (s : I → D → Prop) (b : ℕ) :=
  ∀ t : Finset I, t.Nonempty → t.card ≤ b → together r t → together s t

theorem Refines.lower {r : I → C → Prop} {s : I → D → Prop} (h : Refines r s b)
    {k : ℕ} (le : k ≤ b) : Refines r s k :=
  fun t ne hk => h t ne (hk.trans le)

namespace System

variable (M : System X A O W) (k : X → I) (r : I → C → Prop)

def addSensor : System X A (O × C) W where
  accept := M.accept
  step x a b y := M.step x a b.1 y ∧ r (k y) b.2

def cell (p : Set X) (c : C) := {x ∈ p | r (k x) c}

def observed (p : Set X) (n : ℕ) := ∀ c, (M.addSensor k r).wins (cell k r p c) n

theorem sensor_post (p : Set X) (a : A) (o : O) (c : C) :
    (M.addSensor k r).post p a (o,c) = cell k r (M.post p a o) c := by
  ext y
  constructor
  · rintro ⟨x,hx,h,hr⟩
    exact ⟨⟨x,hx,h⟩,hr⟩
  · rintro ⟨⟨x,hx,h⟩,hr⟩
    exact ⟨x,hx,h,hr⟩

theorem sensor_enabled (total : ∀ i, ∃ c, r i c) (x : X) (a : A) :
    (M.addSensor k r).enabled x a ↔ M.enabled x a := by
  constructor
  · rintro ⟨oc,y,h,_⟩
    exact ⟨oc.1,y,h⟩
  · rintro ⟨o,y,h⟩
    obtain ⟨c,hc⟩ := total (k y)
    exact ⟨(o,c),y,h,hc⟩

theorem sensor_zero (p : Set X) : (M.addSensor k r).wins p 0 ↔ M.wins p 0 := by
  rw [zero,zero]
  rfl

theorem sensor_succ (total : ∀ i, ∃ c, r i c) (p : Set X) (n : ℕ) :
    (M.addSensor k r).wins p (n+1) ↔ M.wins p 0 ∨
      ∃ a, (∀ x ∈ p, M.enabled x a) ∧ ∀ o, M.observed k r (M.post p a o) n := by
  rw [succ,sensor_zero]
  simp only [Prod.forall,sensor_enabled M k r total,sensor_post,observed]

theorem ignore_sensor (total : ∀ i, ∃ c, r i c) {p : Set X} (h : M.wins p n) :
    (M.addSensor k r).wins p n := by
  induction n generalizing p with
  | zero => exact (M.sensor_zero ..).mpr h
  | succ n ih =>
    rw [M.sensor_succ k r total]
    rcases (M.succ ..).mp h with done | ⟨a,ok,next⟩
    · exact .inl done
    exact .inr ⟨a,ok,fun o _ => (M.addSensor ..).wins_down (fun _ hx => hx.1) (ih (next o))⟩

/-- A common report that can always be sent erases the entire advantage,
even with repeated readings. -/
theorem erase_sensor {c : C} (common : ∀ x, r (k x) c) {p : Set X}
    (h : (M.addSensor k r).wins p n) : M.wins p n := by
  induction n generalizing p with
  | zero => exact (M.sensor_zero ..).mp h
  | succ n ih =>
    rcases (succ ..).mp h with done | ⟨a,ok,next⟩
    · exact M.extend _ (Nat.zero_le _) ((M.sensor_zero ..).mp done)
    refine (M.succ ..).mpr (.inr ⟨a,?_,?_⟩)
    · intro x hx
      obtain ⟨b,y,step,_⟩ := ok x hx
      exact ⟨b.1,y,step⟩
    · intro o
      apply M.wins_down _ (ih (next (o,c)))
      rw [sensor_post]
      exact fun _ hx => ⟨hx,common _⟩

variable {M} {J : Set X → Prop}

theorem TerminalBound.sensor (T : M.TerminalBound J b)
    (down : ∀ p q, J p → q ⊆ p → J q) : (M.addSensor k r).TerminalBound J b where
  closed p hp a oc := by
    obtain ⟨o,c⟩ := oc
    rw [sensor_post]
    exact down _ _ (T.closed p hp a o) (fun _ hx => hx.1)
  keep := T.keep

end System
end Mettapedia.Combinatorics.WitnessRigidity.Contingent
