import Mettapedia.Combinatorics.WitnessRigidity.FixedWitnessConverse

/-!
# For arbitrary continuations use simultaneous strict tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
open Finset Priced
open scoped Classical

variable {W X : Type*} {R : W → X → Prop} {p : W → X → ℝ}
  {w v : W} {s d t : Finset W} {u : W → ℝ} {x : X} {ε : ℝ}

/-- A rival can be excluded separately when it is unavailable or its
extra price is strictly above its threshold. One continuation must
exclude all rivals at the relaxed thresholds. -/
def Intersection (R : W → X → Prop) (p : W → X → ℝ) (w : W) (d : Finset W) (ε : ℝ) :=
  ∀ b : W → ℝ,
    (∀ v ∈ d, ∃ z, R w z ∧ (R v z → b v + ε < gap p w v z)) →
    ∃ x, R w x ∧ ∀ v ∈ d, R v x → b v < gap p w v x

theorem Uniform.intersection (h : Uniform R p w d ε) (fresh : w ∉ d) :
    Intersection R p w d ε := by
  intro b separate
  let u := fun v => if v = w then (0 : ℝ) else -b v
  have self : u w = 0 := by simp [u]
  have alt (v) (hv : v ∈ d) : u v = -b v := by
    have ne : v ≠ w := fun e => fresh (e ▸ hv)
    simp [u,ne]
  by_contra! no
  have a : Adaptive R p w d u := by
    intro x hx
    obtain ⟨v,hv,r,l⟩ := no x hx
    unfold gap at l
    exact ⟨v,hv,r,by rw [self,alt v hv]; linarith⟩
  obtain ⟨v,hv,e⟩ := h u a
  obtain ⟨z,hz,f⟩ := separate v hv
  obtain ⟨r,l⟩ := e z hz
  have strict := f r
  rw [self,alt v hv] at l
  unfold gap at strict
  linarith

theorem Intersection.uniform (h : Intersection R p w d ε) : Uniform R p w d ε := by
  intro u a
  by_contra! bad
  have cut (v) (hv : v ∈ d) :
      ∃ z, R w z ∧ (R v z → u w - u v + ε < gap p w v z) := by
    have e := bad v hv
    unfold Early at e
    push Not at e
    obtain ⟨z,hz,t⟩ := e
    exact ⟨z,hz,fun r => by unfold gap; linarith [t r]⟩
  obtain ⟨x,hx,t⟩ := h (fun v => u w-u v) cut
  obtain ⟨v,hv,r,l⟩ := a x hx
  have e := t v hv r
  unfold gap at e
  linarith

theorem intersection_iff (fresh : w ∉ d) :
    Intersection R p w d ε ↔ Uniform R p w d ε :=
  ⟨Intersection.uniform,fun h => h.intersection fresh⟩

end Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
