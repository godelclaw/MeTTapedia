import MettapediaFourColor.LocalPortDiameterCross

/-!
# When a rim block must flip alone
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

namespace Diameter
open Vertex
attribute [local instance] Classical.propDecidable

variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p q : W → Ink}
  {a b : Ink} {i j k l : Fin 6}

variable {w t : Word 6}

/-- The two-step bound here only concerns travel along the rim itself. -/
abbrev Next (w : Word 6) (a : Ink) (i j : Fin 6) :=
  i = j ∨ ((i+1 = j ∨ j+1 = i) ∧ w i + w j = a)

abbrev Block (w : Word 6) (a : Ink) (i j : Fin 6) :=
  ∃ k, Next w a i k ∧ Next w a k j

abbrev TwoBlocks (w : Word 6) (a : Ink) (i k : Fin 6) :=
  ∀ r, w r = w i ∨ w r = w i + a → Block w a i r ∨ Block w a k r

def change (w : Word 6) (a : Ink) (i : Fin 6) : Word 6 :=
  fun j => if Block w a i j then w j + a else w j

abbrev Through (H : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W) (a : Ink) (i k : Fin 6) :=
  (chains H p a).Reachable (z i) (z k)

variable (ring : ∀ i, H.Adj (z i) (z (i + 1))) (eq : p ∘ z = w)
include ring eq

theorem next_link (h : Next w a i j) : Through H p z a i j := by
  rcases h with rfl|⟨step,col⟩
  · exact Reachable.rfl
  have E : H.Adj (z i) (z j) := by
    rcases step with rfl|rfl
    · exact ring _
    exact (ring _).symm
  have u : (chains H p a).Adj (z i) (z j) := ⟨E,by
    rw [show p (z i) = w i from congrFun eq _, show p (z j) = w j from congrFun eq _,col]⟩
  exact u.reachable

theorem block_link (h : Block w a i j) : Through H p z a i j := by
  obtain ⟨r,l,u⟩ := h
  exact (next_link ring eq l).trans (next_link ring eq u)

theorem read_change (parts : TwoBlocks w a i k)
    (apart : ¬Through H p z a i k) :
    Vertex.flip H p a (z i) ∘ z = change w a i := by
  funext j
  have h : Through H p z a i j ↔ Block w a i j := by
    refine ⟨fun l => ?_,block_link ring eq⟩
    have e := two_colours l
    rw [show p (z i) = w i from congrFun eq _,show p (z j) = w j from congrFun eq _] at e
    exact (parts j e).resolve_right (fun g => apart (l.trans (block_link ring eq g).symm))
  change (if Through H p z a i j then p (z j) + a else p (z j)) = _
  rw [show p (z j) = w j from congrFun eq _]
  exact if_congr h rfl rfl

end Diameter
end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
