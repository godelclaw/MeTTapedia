import MettapediaFourColor.LocalPortFloodAxialPetal

/-!
# Anchors at the private position opposite a pentagon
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
open EvenWheelBoundaryReading Fin.NatCast
open Crown (ink)
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


variable {k : ℕ} [NeZero k]

/-- The outer vertex across the third petal touches only that petal. -/
def Axial (L : Layout 1 k) (j : Fin k) :=
  L.Joined 3 j ∧ ∀ i, L.Joined i j → i = 3

structure AxialTest (L : Layout 1 k) (A : Set (Fin k)) : Prop where
  test : Test L A
  sides : Flanks (· ∈ A)
  mark : ∀ j, Axial L j → j ∈ A ∧ ∀ i ∈ A, i = j ∨ Twin L i

def along565656 : Set (Fin 9) := {i | i = 0 ∨ i = 3 ∨ i = 5 ∨ i = 7}

theorem axis565656 : AxialTest rim565656 along565656 := by
  refine ⟨⟨?_,?_,?_,Fin.val,?_⟩,?_,?_⟩
  all_goals
    simp only [Layout.Spaced,Touches,First,Twin,Axial,Layout.Joined,Near,Order,Forward,Flanks,
      along565656,Set.mem_ofPred_eq]
    decide +kernel

def along565666 : Set (Fin 10) := {i | i = 0 ∨ i = 3 ∨ i = 5 ∨ i = 8}

theorem axis565666 : AxialTest rim565666 along565666 := by
  refine ⟨⟨?_,?_,?_,Fin.val,?_⟩,?_,?_⟩
  all_goals
    simp only [Layout.Spaced,Touches,First,Twin,Axial,Layout.Joined,Near,Order,Forward,Flanks,
      along565666,Set.mem_ofPred_eq]
    decide +kernel

def along566656 : Set (Fin 10) := {i | i = 1 ∨ i = 3 ∨ i = 6 ∨ i = 8}

theorem axis566656 : AxialTest rim566656 along566656 := by
  refine ⟨⟨?_,?_,?_,(fun i => (1 - i).val),?_⟩,?_,?_⟩
  all_goals
    simp only [Layout.Spaced,Touches,First,Twin,Axial,Layout.Joined,Near,Order,Forward,Flanks,
      along566656,Set.mem_ofPred_eq]
    decide +kernel

end Flood

end
end FourColor.Augment.Local.Port.Height
