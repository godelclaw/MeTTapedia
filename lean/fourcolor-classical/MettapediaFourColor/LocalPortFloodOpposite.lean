import MettapediaFourColor.LocalPortFloodHex

/-!
# All exceptional contacts for the two choices of anchors
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Wheel
open Fin.NatCast
set_option synthInstance.maxSize 4096

def Opposed (a b i j : Fin 11) := (i = a ∧ j = b) ∨ (i = b ∧ j = a)
def Checks (A : Set (Fin 11)) (a b : Fin 11) :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Opposed 3 9 i j ∨ Opposed a b i j ∨ Quick hex i j

theorem east_test : Test hex east := by
  constructor
  · unfold Layout.Spaced
    simp only [east,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Touches Near
    simp only [east,Set.mem_ofPred_eq]
    decide +kernel
  · unfold First Twin Layout.Joined Near
    simp only [east,Set.mem_ofPred_eq]
    decide +kernel
  · refine ⟨fun i => if i = 0 then 11 else i.val,?_⟩
    unfold Order Forward Near
    simp only [east,Set.mem_ofPred_eq]
    decide +kernel

theorem east_checks : Checks east 0 5 := by
  unfold Checks Opposed Quick Arc Near Layout.Joined
  simp only [east,Set.mem_ofPred_eq]
  decide +kernel


theorem west_test : Test hex west := by
  constructor
  · unfold Layout.Spaced
    simp only [west,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Touches Near
    simp only [west,Set.mem_ofPred_eq]
    decide +kernel
  · unfold First Twin Layout.Joined Near
    simp only [west,Set.mem_ofPred_eq]
    decide +kernel
  · refine ⟨Fin.val,?_⟩
    unfold Order Forward Near
    simp only [west,Set.mem_ofPred_eq]
    decide +kernel

theorem west_checks : Checks west 1 7 := by
  unfold Checks Opposed Quick Arc Near Layout.Joined
  simp only [west,Set.mem_ofPred_eq]
  decide +kernel

end Flood

end
end FourColor.Augment.Local.Port.Height
