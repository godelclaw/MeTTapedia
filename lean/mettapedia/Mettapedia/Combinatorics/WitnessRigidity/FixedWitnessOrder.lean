import Mettapedia.Combinatorics.WitnessRigidity.FixedWitnessProduct

/-!
# From continuation-specific prices to the order of uniform replacements
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
open Finset Priced
open scoped Classical

variable {W X : Type*} {R : W → X → Prop} {p : W → X → ℝ}
  {w v : W} {s d t : Finset W} {u : W → ℝ} {x : X} {ε : ℝ}

/-- Each row admits a single test for all its rivals. -/
def Complete (R : W → X → Prop) (p : W → X → ℝ) :=
  ∀ w, ∃ x, R w x ∧ ∀ v, Tests R p w v 0 x

/-- Two rows are distinct as soon as one has a different support or the
difference in prices varies over their support. -/
def Separated (R : W → X → Prop) (p : W → X → ℝ) :=
  ∀ v w, (∀ x, R w x ↔ R v x) →
    ∀ b : ℝ, (∀ x, R w x → gap p w v x = b) → v = w

def Dominates (R : W → X → Prop) (p : W → X → ℝ) (u : W → ℝ) (v w : W) :=
  Early R p w v u 0

theorem refl (R : W → X → Prop) (p : W → X → ℝ) (u : W → ℝ) (w : W) :
    Dominates R p u w w := fun _ h => ⟨h,by simp⟩

theorem Dominates.trans {z : W} (a : Dominates R p u z v) (b : Dominates R p u v w) :
    Dominates R p u z w := by
  intro x r
  obtain ⟨rv,l⟩ := b x r
  obtain ⟨rz,q⟩ := a x rv
  exact ⟨rz,by linarith⟩

theorem Dominates.antisymm (h : Separated R p) (a : Dominates R p u v w)
    (b : Dominates R p u w v) : v = w := by
  refine h v w (fun x => ⟨fun r => (a x r).1,fun r => (b x r).1⟩) (u w-u v) ?_
  intro x r
  unfold gap
  linarith [(a x r).2,(b x (a x r).1).2]

theorem Complete.covers (h : Complete R p) :
    Covers R (TropicalMenu.shift p u) s d ↔ ∀ w ∈ s, ∃ v ∈ d, Dominates R p u v w := by
  rw [covers_iff_adaptive]
  constructor
  · intro a w hw
    obtain ⟨x,hx,t⟩ := h w
    have j : Joint R p w d 0 := ⟨x,hx,fun v _ => t v⟩
    exact j.uniform u (a w hw)
  rintro a w hw x r
  obtain ⟨v,hv,b⟩ := a w hw
  obtain ⟨rv,l⟩ := b x r
  exact ⟨v,hv,rv,by simpa using l⟩

theorem Complete.private_iff (h : Complete R p) :
    Private R (TropicalMenu.shift p u) s ↔
      ∀ w ∈ s, ∀ v ∈ s, Dominates R p u v w → v = w := by
  constructor
  · intro a w hw v hv b
    obtain ⟨x,r,t⟩ := a w hw
    obtain ⟨rv,l⟩ := b x r
    exact t v hv rv (by simpa [TropicalMenu.shift] using l)
  intro a w hw
  obtain ⟨x,hx,t⟩ := h w
  refine ⟨x,hx,fun v hv r l => a w hw v hv ?_⟩
  intro z hz
  obtain ⟨b,e⟩ := t v r z hz
  unfold TropicalMenu.shift at l
  unfold gap at e
  exact ⟨b,by linarith⟩

end Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
