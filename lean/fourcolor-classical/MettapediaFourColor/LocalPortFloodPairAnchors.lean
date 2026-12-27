import MettapediaFourColor.LocalPortFloodRunAnchors

/-!
# Anchoring the 565666 and 566656 hexagons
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

def rim565666 : Layout 1 10 := ⟨![1, 2, 1, 2, 2, 2], ![0, 1, 3, 4, 6, 8]⟩
def ends565666 : Set (Fin 10) := {i | i = 0 ∨ i = 3 ∨ i = 6 ∨ i = 8}

theorem order565666 : rim565666.Ordered := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  constructor
  · have inj : ∀ i j : rim565666.Owner,
        rim565666.place i = rim565666.place j → i = j := by decide +kernel
    exact fun {i j} => inj i j
  · unfold Function.Surjective
    decide +kernel

theorem anchor565666 (play : rim565666.Strategy ends565666) : FromZero rim565666 := by
  refine ⟨ends565666,⟨⟨?_,?_,?_,Fin.val,?_⟩,?_,?_,play⟩,Or.inl rfl⟩
  · unfold Layout.Spaced
    simp only [ends565666,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Touches Near
    simp only [ends565666,Set.mem_ofPred_eq]
    decide +kernel
  · unfold First Twin Layout.Joined Near
    simp only [ends565666,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Order Forward Near
    simp only [ends565666,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Twin Layout.Joined
    simp only [ends565666,Set.mem_ofPred_eq]
    decide +kernel
  unfold Flanks Near
  simp only [ends565666,Set.mem_ofPred_eq]
  decide +kernel

def rim566656 : Layout 1 10 := ⟨![1, 2, 2, 2, 1, 2], ![0, 1, 3, 5, 7, 8]⟩
def ends566656 : Set (Fin 10) := {i | i = 0 ∨ i = 3 ∨ i = 5 ∨ i = 7}

theorem order566656 : rim566656.Ordered := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  constructor
  · have inj : ∀ i j : rim566656.Owner,
        rim566656.place i = rim566656.place j → i = j := by decide +kernel
    exact fun {i j} => inj i j
  · unfold Function.Surjective
    decide +kernel

theorem anchor566656 (play : rim566656.Strategy ends566656) : FromZero rim566656 := by
  refine ⟨ends566656,⟨⟨?_,?_,?_,Fin.val,?_⟩,?_,?_,play⟩,Or.inl rfl⟩
  · unfold Layout.Spaced
    simp only [ends566656,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Touches Near
    simp only [ends566656,Set.mem_ofPred_eq]
    decide +kernel
  · unfold First Twin Layout.Joined Near
    simp only [ends566656,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Order Forward Near
    simp only [ends566656,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Twin Layout.Joined
    simp only [ends566656,Set.mem_ofPred_eq]
    decide +kernel
  unfold Flanks Near
  simp only [ends566656,Set.mem_ofPred_eq]
  decide +kernel

end Flood

end
end FourColor.Augment.Local.Port.Height
