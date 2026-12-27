import Mettapedia.Combinatorics.WitnessRigidity.RoundCapacityDeletion

/-!
# Parallel access to a family of tests

All predicates within one round are chosen before any of their answers are
received. Later batches can depend on the complete history.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RoundCapacity
open Finset Priced Disclosure
open scoped Classical

variable {X Y V W I : Type*} {n m k : ℕ}

/-- The available predicates are given extensionally. -/
inductive Uses (F : (X → Bool) → Prop) : Protocol X V → Prop
  | stop (v : V) : Uses F (.stop v)
  | ask (m : ℕ) (q : X → Fin m → Bool) (next : (Fin m → Bool) → Protocol X V)
      (allow : ∀ i, F (fun x => q x i)) (tail : ∀ r, Uses F (next r)) :
      Uses F (.ask m q next)

def Increasing (f : Finset W → Bool) :=
  ∀ s d, d ⊆ s → f d = true → f s = true

def Tests (A : I → Finset W) (f : Finset W → Bool) :=
  ∃ i, ∀ s, f s = answer A s i

theorem tests_increase (A : I → Finset W) : ∀ f, Tests A f → Increasing f := by
  rintro f ⟨i, e⟩ s d sub h
  rw [e, answer_iff] at h ⊢
  obtain ⟨w, hw, good⟩ := h
  exact ⟨w, sub hw, good⟩

theorem Uses.weaken {F G : (X → Bool) → Prop} (inc : ∀ f, F f → G f)
    {p : Protocol X V} (h : Uses F p) : Uses G p := by
  induction h with
  | stop => exact .stop _
  | ask m q next allow _ ih => exact .ask m q next (fun i => inc _ (allow i)) ih

theorem Uses.valid {p : Protocol (Finset W) V} (h : Uses Increasing p) :
    p.Valid (deletion W) := by
  induction h with
  | stop => exact True.intro
  | ask m q next allow _ ih =>
    rw [Protocol.Valid]
    exact ⟨⟨_, falls_bits (fun x y _ hy i => allow i x y hy.1), positive_bound _⟩, ih⟩

/-- Only realized lists of charges are constrained. -/
def Solves (F : (Finset W → Bool) → Prop) (t a : Finset W) (budget : List ℕ → Prop) :=
  ∃ p : Protocol (Finset W) (Option W), Uses F p ∧
    ∀ s ⊆ t, Correct s a (p.output s) ∧ budget (p.path s)

theorem necessary {t a : Finset W} (sub : a ⊆ t) {budget : List ℕ → Prop}
    (h : Solves Increasing t a budget) :
    ∃ b, budget b ∧ a.card < capacity b := by
  obtain ⟨p, use, ok⟩ := h
  obtain ⟨z, hz, le⟩ := extraction sub use.valid (fun s hs => (ok s hs).1)
  exact ⟨_, (ok z (hz.trans sub)).2, le⟩

end Mettapedia.Combinatorics.WitnessRigidity.RoundCapacity
