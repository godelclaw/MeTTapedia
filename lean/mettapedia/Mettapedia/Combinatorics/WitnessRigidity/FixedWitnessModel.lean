import Mettapedia.Combinatorics.WitnessRigidity.TropicalMenuOffsets
import Mettapedia.Combinatorics.WitnessRigidity.DisclosureChains

/-!
# When a witness can be selected before seeing the continuation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
open Finset Priced
open scoped Classical

variable {W X : Type*} {R : W → X → Prop} {p : W → X → ℝ}
  {w v : W} {s d t : Finset W} {u : W → ℝ} {x : X} {ε : ℝ}

/-- The extra cost of using v in place of w when both are available. -/
noncomputable def gap (p : W → X → ℝ) (w v : W) (x : X) := p v x - p w x

/-- At x, any successful comparison with v gives an upper bound at every
other continuation of w, up to slack ε. Unavailable rivals cost nothing
to rule out at this test. -/
def Tests (R : W → X → Prop) (p : W → X → ℝ) (w v : W) (ε : ℝ) (x : X) :=
  R v x → ∀ z, R w z → R v z ∧ gap p w v z ≤ gap p w v x + ε

def Joint (R : W → X → Prop) (p : W → X → ℝ) (w : W) (d : Finset W) (ε : ℝ) :=
  ∃ x, R w x ∧ ∀ v ∈ d, Tests R p w v ε x

/-- Each continuation can select a different alternative. The offset is
the price already paid for the history leading to each witness. -/
def Adaptive (R : W → X → Prop) (p : W → X → ℝ) (w : W) (d : Finset W) (u : W → ℝ) :=
  ∀ x, R w x → ∃ v ∈ d, R v x ∧ p v x + u v ≤ p w x + u w

/-- Select one replacement for every continuation of w. -/
def Early (R : W → X → Prop) (p : W → X → ℝ) (w v : W) (u : W → ℝ) (ε : ℝ) :=
  ∀ x, R w x → R v x ∧ p v x + u v ≤ p w x + u w + ε

def Uniform (R : W → X → Prop) (p : W → X → ℝ) (w : W) (d : Finset W) (ε : ℝ) :=
  ∀ u, Adaptive R p w d u → ∃ v ∈ d, Early R p w v u ε

theorem Joint.uniform (h : Joint R p w d ε) : Uniform R p w d ε := by
  intro u a
  obtain ⟨x,hx,t⟩ := h
  obtain ⟨v,hv,r,le⟩ := a x hx
  refine ⟨v,hv,fun z hz => ?_⟩
  obtain ⟨b,e⟩ := t v hv r z hz
  unfold gap at e
  exact ⟨b,by linarith⟩

theorem Joint.mono (h : Joint R p w d ε) (k : t ⊆ d) : Joint R p w t ε := by
  obtain ⟨x,hx,t⟩ := h
  exact ⟨x,hx,fun v hv => t v (k hv)⟩

theorem Joint.weaken {δ : ℝ} (h : Joint R p w d ε) (le : ε ≤ δ) : Joint R p w d δ := by
  obtain ⟨x,hx,t⟩ := h
  refine ⟨x,hx,fun v hv r z hz => ?_⟩
  obtain ⟨b,e⟩ := t v hv r z hz
  exact ⟨b,e.trans (add_le_add_right le _)⟩

theorem covers_iff_adaptive :
    Covers R (TropicalMenu.shift p u) s d ↔ ∀ w ∈ s, Adaptive R p w d u := Iff.rfl

end Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
