import Mettapedia.Combinatorics.WitnessRigidity.RoundCapacityBlocks

/-!
# Every constraint on realized schedules reduces to a product test

No closure assumptions are needed on the set of permitted schedules.
The whole schedule can be fixed in advance. This still permits the
choice of tests to depend on earlier rounds.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RoundCapacity
open Finset Priced Disclosure
open scoped Classical

variable {X Y V W I : Type*} {n m k : ℕ}

variable {A : I → Finset W} {a t : Finset W}

theorem attain (full : AllSubsets A a) (b : List ℕ) : CanReturn A a b := by
  induction b with
  | nil =>
    intro d _ size fallback
    have e : d = ∅ := card_eq_zero.mp (by simpa using size)
    subst d
    exact ⟨.stop fallback, ⟨.stop _, fun _ => rfl⟩,
      fun s => .inr ⟨by simp [Hit], rfl⟩⟩
  | cons m tail ih =>
    intro d hd size fallback
    obtain ⟨q, next, ready, works⟩ := first_batch (m := m) full ih hd size fallback
    exact ⟨.ask m (replies A q) next, ⟨.ask m _ next
      (fun i => ⟨q i, fun _ => rfl⟩) (fun r => (ready r).1),
      fun s => by rw [Protocol.path, (ready _).2]⟩, works⟩

theorem sufficient (full : AllSubsets A a) (b : List ℕ) (bound : a.card < capacity b) :
    ∃ p : Protocol (Finset W) (Option W), Uses (Tests A) p ∧
      ∀ s, Correct s a (p.output s) ∧ p.path s = b := by
  obtain ⟨p, ready, works⟩ := attain full b a (Subset.refl _) bound none
  refine ⟨p, ready.1, fun s => ⟨?_, ready.2 s⟩⟩
  rcases works s with ⟨v, hv, he, eq⟩ | ⟨miss, eq⟩
  · rw [eq]; exact ⟨hv, he⟩
  · rw [eq]; exact miss

theorem schedule_iff {F : (Finset W → Bool) → Prop} (sub : a ⊆ t)
    (mono : ∀ f, F f → Increasing f) (full : AllSubsets A a)
    (inc : ∀ f, Tests A f → F f) (budget : List ℕ → Prop) :
    Solves F t a budget ↔ ∃ b, budget b ∧ a.card < capacity b := by
  constructor
  · rintro ⟨p, use, ok⟩
    exact necessary sub ⟨p, use.weaken mono, ok⟩
  rintro ⟨b, hb, bound⟩
  obtain ⟨p, use, ok⟩ := sufficient full b bound
  exact ⟨p, use.weaken inc, fun s _ => ⟨(ok s).1, (ok s).2.symm ▸ hb⟩⟩

theorem hits_iff (sub : a ⊆ t) (full : AllSubsets A a) (budget : List ℕ → Prop) :
    Solves (Tests A) t a budget ↔ ∃ b, budget b ∧ a.card < capacity b :=
  schedule_iff sub (tests_increase A) full (fun _ h => h) budget

theorem monotone_iff (sub : a ⊆ t) (budget : List ℕ → Prop) :
    Solves Increasing t a budget ↔ ∃ b, budget b ∧ a.card < capacity b :=
  schedule_iff sub (fun _ h => h) (A := id) (fun d _ => ⟨d, rfl⟩)
    (tests_increase _) budget

theorem fixed_iff (sub : a ⊆ t) (full : AllSubsets A a) (b : List ℕ) :
    Solves (Tests A) t a (· = b) ↔ a.card < capacity b := by
  rw [hits_iff sub full]
  simp

end Mettapedia.Combinatorics.WitnessRigidity.RoundCapacity
