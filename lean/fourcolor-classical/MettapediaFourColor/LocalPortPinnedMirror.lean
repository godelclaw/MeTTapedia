import MettapediaFourColor.LocalPortPinnedPath

/-!
# Switch just the loose components of the third pair
-/
namespace FourColor.Augment.Local.Port.Vertex.Pinned
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}

open Vertex.Exchange.Star.Double
attribute [local instance] Classical.propDecidable

/-- Only the 0 and 3 components meeting a zero terminal count as anchored. -/
def Anchor (H : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W) (v : W) :=
  (chains H p (ink 3)).Reachable (z 0) v ∨ (chains H p (ink 3)).Reachable (z 3) v

def change (H : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W) (v : W) :=
  (p v = 0 ∨ p v = ink 3) ∧ ¬Anchor H p z v

def mirror (H : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W) (v : W) :=
  if change H p z v then p v + ink 3 else p v

theorem together {i j : W} (e : (chains H p (ink 3)).Adj i j) :
    change H p z i → change H p z j := by
  rintro ⟨col,no⟩
  have move : ∀ a b : Ink, a+b = ink 3 → a = 0 ∨ a = ink 3 → b = 0 ∨ b = ink 3 :=
    by decide +kernel
  refine ⟨move _ _ e.2 col,fun h => no ?_⟩
  exact Or.imp (fun r => r.trans e.reachable.symm) (fun r => r.trans e.reachable.symm) h

theorem mirrored (ok : Vertex.Proper H p) (z : Fin 6 → W) :
    Cube.Phase H p (mirror H p z) (ink 3) := by
  refine ⟨by decide +kernel,?_,?_⟩
  · intro i j ij clash
    have same := ok ij
    have eq : ∀ a b : Ink, a ≠ b → a+ink 3 = b ∨ a = b+ink 3 → a+b = ink 3 :=
      by decide +kernel
    unfold mirror at clash
    split at clash <;> rename_i a <;> split at clash <;> rename_i b
    · exact same (add_right_cancel clash)
    · exact b (together (H := H) (p := p) ⟨ij,eq _ _ same (.inl clash)⟩ a)
    · exact a (together (H := H) (p := p) ⟨ij.symm,eq _ _ same.symm (.inl clash.symm)⟩ b)
    exact same clash
  intro i
  unfold mirror
  split <;> simp

theorem at_rim (word : p ∘ z = doubleWord) : mirror H p z ∘ z = doubleWord := by
  funext k
  have value : p (z k) = doubleWord k := congrFun word k
  have no : ¬change H p z (z k) := by
    rintro ⟨ok,free⟩
    rw [value] at ok
    rcases (show ∀ i : Fin 6, doubleWord i = 0 ∨ doubleWord i = ink 3 → i = 0 ∨ i = 3 by
      decide +kernel) k ok with rfl|rfl
    · exact free (.inl .rfl)
    exact free (.inr .rfl)
  exact (ite_eq_right no).trans value

theorem at_colour {v : W} {a : Ink} (one : a = ink 1 ∨ a = ink 2) :
    mirror H p z v = a ↔ p v = a := by
  unfold mirror
  split
  · rename_i h
    exact (show ∀ u a : Ink, a = ink 1 ∨ a = ink 2 → u = 0 ∨ u = ink 3 →
      (u+ink 3 = a ↔ u = a) by decide +kernel) _ _ one h.1
  rfl

theorem fixed {v : W} (c : p v = ink 3) :
    mirror H p z v = ink 3 ↔ Anchor H p z v := by
  unfold mirror change
  rw [c]
  by_cases a : Anchor H p z v
  · simp only [a, not_true_eq_false, and_false, ite_false]
  rw [ite_eq_left ⟨Or.inr rfl,a⟩]
  exact iff_of_false (by decide +kernel) a

end
end FourColor.Augment.Local.Port.Vertex.Pinned
