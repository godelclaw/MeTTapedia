import MettapediaFourColor.LocalPortThreeFivesTrees

/-!
# Labels for the three original corner components
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Ternary
namespace ThreeFives
open EvenWheelBoundaryReading

variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p q : W → Ink}
  {a b : Ink} {i j k : Fin 6}

open Vertex


attribute [local instance] Classical.propDecidable
variable {S : Finset W}

def corner : Fin 3 → Fin 6 := ![0,2,4]

theorem corner_tip (l : Fin 3) : Tip (corner l) :=
  (show ∀ l, Tip (corner l) by decide +kernel) l

def tags (H : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W) (a : Ink) (x : W) : Fin 3 :=
  if h : ∃ t, (chains H p a).Reachable (z (corner t)) x then h.choose else 0

def named (a x : Ink) := x = 0 ∨ x = a

theorem Rigid.label {x : W} (h : Rigid H z S p) (e : x ∈ S) (f : Free a)
    (col : named a (p x)) :
    (chains H p a).Reachable (z (corner (tags H p z a x))) x := by
  obtain ⟨i,u,c⟩ := hit_tip h e f col
  obtain ⟨j,rfl⟩ := (show ∀ i, Tip i → ∃ j, corner j = i by decide +kernel) i u
  have yes : ∃ t, (chains H p a).Reachable (z (corner t)) x := ⟨j,c⟩
  rw [tags,dite_eq_left yes]
  exact yes.choose_spec

theorem Rigid.tag_iff {x : W} (h : Rigid H z S p) (e : x ∈ S) (f : Free a)
    (col : named a (p x)) (l : Fin 3) :
    (chains H p a).Reachable (z (corner l)) x ↔ l = tags H p z a x := by
  have c := h.label e f col
  have inj := (show ∀ i j, corner i = corner j → i = j by decide +kernel)
  exact ⟨fun d => inj _ _ (unique_source (network h.toWatch) f
    (corner_tip _) (corner_tip _) d c),fun eq => eq.symm ▸ c⟩

theorem Rigid.equal_tag {x y : W} (h : Rigid H z S p) (adj : H.Adj x y) (f : Free a)
    (col : named a (p x)) (col' : named a (p y)) :
    tags H p z a x = tags H p z a y := by
  have sum : p x + p y = a :=
    (show ∀ x y a : Ink, x ≠ y → (x = 0 ∨ x = a) → (y = 0 ∨ y = a) →
      x+y = a by decide +kernel) _ _ _ (h.good adj) col col'
  have step : (chains H p a).Adj x y := ⟨adj,sum⟩
  exact (h.tag_iff (h.ends adj.symm) f col' _).mp
    ((h.label (h.ends adj) f col).trans step.reachable)

def member (a b x : Ink) (t l : Fin 3) : Bool :=
  if x = 0 then decide (l ≠ t) else if x = a then decide (l = t) else decide (x = b)

theorem Rigid.read {x : W} (h : Rigid H z S p) (e : x ∈ S) (f : Free a) (g : Free b)
    (ne : a ≠ b) (l : Fin 3) :
    member a b (p x) (tags H p z a x) l = true ↔
      named b (Vertex.flip H p a (z (corner l)) x) := by
  rw [Vertex.flip]
  by_cases col : named a (p x)
  · rw [if_congr (h.tag_iff e f col l) rfl rfl]
    exact (show ∀ a b x t l, Free a → Free b → a ≠ b → (x = 0 ∨ x = a) →
      (member a b x t l = true ↔ named b (if l = t then x+a else x))
      by unfold named; decide +kernel) a b _ _ _ f g ne col
  have no : ¬(chains H p a).Reachable (z (corner l)) x := by
    intro c
    have d := two_colours c
    rw [at_tip h.toWatch (corner_tip _),zero_add] at d
    exact col d
  rw [ite_eq_right no]
  exact (show ∀ a b x t l, ¬(x = 0 ∨ x = a) → (member a b x t l = true ↔ named b x)
    by unfold named; decide +kernel) a b _ _ _ col

end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
