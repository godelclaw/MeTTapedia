import MettapediaFourColor.LocalPortFloodPairAnchors

/-!
# Anchoring the 565556 and 565656 hexagons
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

def rim565556 : Layout 1 8 := ⟨![1, 2, 1, 1, 1, 2], ![0, 1, 3, 4, 5, 6]⟩
def ends565556 : Set (Fin 8) := {i | i = 0 ∨ i = 3 ∨ i = 5}

theorem order565556 : rim565556.Ordered := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  constructor
  · have inj : ∀ i j : rim565556.Owner,
        rim565556.place i = rim565556.place j → i = j := by decide +kernel
    exact fun {i j} => inj i j
  · unfold Function.Surjective
    decide +kernel

theorem anchor565556 (play : rim565556.Strategy ends565556) : FromZero rim565556 := by
  refine ⟨ends565556,⟨⟨?_,?_,?_,Fin.val,?_⟩,?_,?_,play⟩,Or.inl rfl⟩
  · unfold Layout.Spaced
    simp only [ends565556,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Touches Near
    simp only [ends565556,Set.mem_ofPred_eq]
    decide +kernel
  · unfold First Twin Layout.Joined Near
    simp only [ends565556,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Order Forward Near
    simp only [ends565556,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Twin Layout.Joined
    simp only [ends565556,Set.mem_ofPred_eq]
    decide +kernel
  unfold Flanks Near
  simp only [ends565556,Set.mem_ofPred_eq]
  decide +kernel

def rim565656 : Layout 1 9 := ⟨![1, 2, 1, 2, 1, 2], ![0, 1, 3, 4, 6, 7]⟩
def ends565656 : Set (Fin 9) := {i | i = 0 ∨ i = 3 ∨ i = 6}

theorem order565656 : rim565656.Ordered := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  constructor
  · have inj : ∀ i j : rim565656.Owner,
        rim565656.place i = rim565656.place j → i = j := by decide +kernel
    exact fun {i j} => inj i j
  · unfold Function.Surjective
    decide +kernel

theorem anchor565656 (play : rim565656.Strategy ends565656) : FromZero rim565656 := by
  refine ⟨ends565656,⟨⟨?_,?_,?_,Fin.val,?_⟩,?_,?_,play⟩,Or.inl rfl⟩
  · unfold Layout.Spaced
    simp only [ends565656,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Touches Near
    simp only [ends565656,Set.mem_ofPred_eq]
    decide +kernel
  · unfold First Twin Layout.Joined Near
    simp only [ends565656,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Order Forward Near
    simp only [ends565656,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Twin Layout.Joined
    simp only [ends565656,Set.mem_ofPred_eq]
    decide +kernel
  unfold Flanks Near
  simp only [ends565656,Set.mem_ofPred_eq]
  decide +kernel

end Flood

end
end FourColor.Augment.Local.Port.Height
