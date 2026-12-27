import MettapediaFourColor.StraightRootLists
import MettapediaFourColor.StraightRootTight
import MettapediaFourColor.StraightOpeningCount

/-!
# A rigid quotient frees both pairs in one split and the near pair in every split
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SimpleGraphDartRotation
open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {G : SimpleGraph V} {n : ℕ}

namespace Strip
variable (s : Strip G 1)

open Rigid
variable {s} (t : s.Seat) {q : s.Label → Ink}
local notation "f" => (q ∘ s.label)
local notation "U" => (s.l 0)
local notation "J" => (s.l 1)
local notation "B" => s.last

/-- On the exterior the two near tips can be separated with any
colour difference. With the difference between the near colour
and the back colour, all four tips are independent. -/
def Unlocked (s : Strip G 1) (p : V → Ink) :=
  (∀ d : Ink, d ≠ 0 → ¬(Vertex.chains s.opened p d).Reachable (s.l 0) (s.r 0)) ∧
  ¬(Vertex.chains s.opened p (p (s.l 0) + p s.last)).Reachable (s.l 1) (s.r 1)

include t in
theorem unlock [Finite V] (ok : Vertex.Proper s.quotient q)
    (solid : Solid s.quotient q) (bad : ¬s.FixedOutside q)
    (room : s.opened.edgeSet.ncard + 16 ≤ 3 * Nat.card V) : s.Unlocked f := by
  obtain ⟨uj,ub,jb⟩ := three_tints t ok bad
  obtain ⟨a,b,c⟩ := lists t ok solid bad
  have ab : f U + f B ≠ f U + f J := fun e => jb (add_left_cancel e.symm)
  have ac : f U + f B ≠ f J + f B := fun e => uj (add_right_cancel e)
  have bc : f U + f J ≠ f J + f B := by
    rw [add_comm (f U)]
    exact fun e => ub (add_left_cancel e)
  constructor
  · intro d nz
    have choices := (show ∀ x y z d : Ink, x ≠ y → x ≠ z → y ≠ z → d ≠ 0 →
      d = x + z ∨ d = x + y ∨ d = y + z by decide +kernel) _ _ _ _ uj ub jb nz
    rcases choices with rfl|rfl|rfl
    · exact Rigid.forced ab ac bc [s.c 0,s.c 1] [J,s.r 1] a b c room
    · exact Rigid.forced ab.symm bc ac [s.c 0,s.c 1] [B] b a c room
    exact Rigid.forced ac.symm bc.symm ab [s.c 0,s.c 1] [J] c a b room
  exact Rigid.forced ab ac bc [s.c 0,s.c 1,U,s.r 0] [] a b c room

end Strip

end
end FourColor.Augment.Local.Straight
