import Mettapedia.Combinatorics.WitnessRigidity.RoundCapacityControls

/-!
# Choice from active requests

A request can have many acceptable witnesses. The input is an unknown
set of active requests. Return a witness serving at least one of them
or report that no such witness is available. The possible requests and
the input itself may both be infinite.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CoverChoice
open Finset Priced RoundCapacity
open scoped Classical

variable {X Y V W P : Type*} {n m k : ℕ} {s d t : Finset W}

/-- The active requests that witness w can serve. -/
def Live (C : W → X → Prop) (U : Set X) (w : W) := ∃ x ∈ U, C w x

def Good (C : W → X → Prop) (s : Finset W) (U : Set X) : Option W → Prop
  | none => ¬∃ w ∈ s, Live C U w
  | some w => w ∈ s ∧ Live C U w

/-- This tests whether the named pool of witnesses can serve at least
one active request. No witness is returned by a test. -/
def Pool (C : W → X → Prop) (s : Finset W) (f : Set X → Bool) :=
  ∃ d ⊆ s, ∀ U, f U = true ↔ ∃ w ∈ d, Live C U w

def MonotoneBit (f : Set X → Bool) :=
  ∀ U V, V ⊆ U → f V = true → f U = true

theorem pool_mono {C : W → X → Prop} : ∀ f, Pool C s f → MonotoneBit f := by
  rintro f ⟨d, _, e⟩ U V sub h
  obtain ⟨w, hw, x, hx, ok⟩ := (e V).mp h
  exact (e U).mpr ⟨w, hw, x, sub hx, ok⟩

/-- Preserve every individual request, without requiring the same
substitute for a witness across different requests. -/
def Represents (C : W → X → Prop) (s d : Finset W) :=
  ∀ w ∈ s, ∀ x, C w x → ∃ v ∈ d, C v x

/-- Costs are charged on the realized paths for allowed requests. -/
def Selects (C : W → X → Prop) (s : Finset W) (F : (Set X → Bool) → Prop)
    (allowed : Set X → Prop) (budget : List ℕ → Prop) :=
  ∃ p : Protocol (Set X) (Option W), Uses F p ∧
    ∀ U, allowed U → Good C s U (p.output U) ∧ budget (p.path U)

variable {C : W → X → Prop}

/-- Retain all requests whose acceptable answers lie in d. -/
def residual (C : W → X → Prop) (s d : Finset W) : Set X :=
  {x | ∀ w ∈ s, C w x → w ∈ d}

theorem residual_mono (C : W → X → Prop) (s : Finset W) (sub : d ⊆ t) :
    residual C s d ⊆ residual C s t :=
  fun _ h w hw e => sub (h w hw e)

theorem residual_test {f : Set X → Bool} (h : MonotoneBit f) :
    Increasing (fun d => f (residual C s d)) :=
  fun _ _ sub => h _ _ (residual_mono _ _ sub)

theorem residual_none :
    Good C s (residual C s d) none ↔ Represents C s (s \ d) := by
  constructor
  · intro h w hw x cx
    by_contra bad
    exact h ⟨w, hw, x, fun v hv cv => by
      by_contra ne
      exact bad ⟨v, mem_sdiff.mpr ⟨hv, ne⟩, cv⟩, cx⟩
  · rintro rep ⟨w, hw, x, hx, cx⟩
    obtain ⟨v, hv, cv⟩ := rep w hw x cx
    exact (mem_sdiff.mp hv).2 (hx v (mem_sdiff.mp hv).1 cv)

end Mettapedia.Combinatorics.WitnessRigidity.CoverChoice
