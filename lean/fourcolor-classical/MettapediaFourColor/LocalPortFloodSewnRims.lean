import MettapediaFourColor.LocalPortFloodTiedGain

/-!
# Anchors around the common end of two short petals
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

def rim565565 : Layout 1 8 := ⟨![1, 2, 1, 1, 2, 1], ![0, 1, 3, 4, 5, 7]⟩
def ends565565 : Set (Fin 8) := {i | i = 0 ∨ i = 3 ∨ i = 5}

theorem order565565 : rim565565.Ordered := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  constructor
  · have inj : ∀ i j : rim565565.Owner,
        rim565565.place i = rim565565.place j → i = j := by decide +kernel
    exact fun {i j} => inj i j
  · unfold Function.Surjective
    decide +kernel

theorem anchor565565 (play : rim565565.Strategy ends565565) : FromZero rim565565 := by
  refine ⟨ends565565,⟨⟨?_,?_,?_,Fin.val,?_⟩,?_,?_,play⟩,Or.inl rfl⟩
  · unfold Layout.Spaced
    simp only [ends565565,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Touches Near
    simp only [ends565565,Set.mem_ofPred_eq]
    decide +kernel
  · unfold First Twin Layout.Joined Near
    simp only [ends565565,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Order Forward Near
    simp only [ends565565,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Twin Layout.Joined
    simp only [ends565565,Set.mem_ofPred_eq]
    decide +kernel
  unfold Flanks Near
  simp only [ends565565,Set.mem_ofPred_eq]
  decide +kernel
def rim565665 : Layout 1 9 := ⟨![1, 2, 1, 2, 2, 1], ![0, 1, 3, 4, 6, 8]⟩
def ends565665 : Set (Fin 9) := {i | i = 0 ∨ i = 3 ∨ i = 6}

theorem order565665 : rim565665.Ordered := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  constructor
  · have inj : ∀ i j : rim565665.Owner,
        rim565665.place i = rim565665.place j → i = j := by decide +kernel
    exact fun {i j} => inj i j
  · unfold Function.Surjective
    decide +kernel

theorem anchor565665 (play : rim565665.Strategy ends565665) : FromZero rim565665 := by
  refine ⟨ends565665,⟨⟨?_,?_,?_,Fin.val,?_⟩,?_,?_,play⟩,Or.inl rfl⟩
  · unfold Layout.Spaced
    simp only [ends565665,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Touches Near
    simp only [ends565665,Set.mem_ofPred_eq]
    decide +kernel
  · unfold First Twin Layout.Joined Near
    simp only [ends565665,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Order Forward Near
    simp only [ends565665,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Twin Layout.Joined
    simp only [ends565665,Set.mem_ofPred_eq]
    decide +kernel
  unfold Flanks Near
  simp only [ends565665,Set.mem_ofPred_eq]
  decide +kernel
def rim566665 : Layout 1 10 := ⟨![1, 2, 2, 2, 2, 1], ![0, 1, 3, 5, 7, 9]⟩
def ends566665 : Set (Fin 10) := {i | i = 0 ∨ i = 3 ∨ i = 5 ∨ i = 7}

theorem order566665 : rim566665.Ordered := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  constructor
  · have inj : ∀ i j : rim566665.Owner,
        rim566665.place i = rim566665.place j → i = j := by decide +kernel
    exact fun {i j} => inj i j
  · unfold Function.Surjective
    decide +kernel

theorem anchor566665 (play : rim566665.Strategy ends566665) : FromZero rim566665 := by
  refine ⟨ends566665,⟨⟨?_,?_,?_,Fin.val,?_⟩,?_,?_,play⟩,Or.inl rfl⟩
  · unfold Layout.Spaced
    simp only [ends566665,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Touches Near
    simp only [ends566665,Set.mem_ofPred_eq]
    decide +kernel
  · unfold First Twin Layout.Joined Near
    simp only [ends566665,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Order Forward Near
    simp only [ends566665,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Twin Layout.Joined
    simp only [ends566665,Set.mem_ofPred_eq]
    decide +kernel
  unfold Flanks Near
  simp only [ends566665,Set.mem_ofPred_eq]
  decide +kernel
def rim566565 : Layout 1 9 := ⟨![1, 2, 2, 1, 2, 1], ![0, 1, 3, 5, 6, 8]⟩
def ends566565 : Set (Fin 9) := {i | i = 0 ∨ i = 3 ∨ i = 6}

theorem order566565 : rim566565.Ordered := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  constructor
  · have inj : ∀ i j : rim566565.Owner,
        rim566565.place i = rim566565.place j → i = j := by decide +kernel
    exact fun {i j} => inj i j
  · unfold Function.Surjective
    decide +kernel

theorem anchor566565 (play : rim566565.Strategy ends566565) : FromZero rim566565 := by
  refine ⟨ends566565,⟨⟨?_,?_,?_,Fin.val,?_⟩,?_,?_,play⟩,Or.inl rfl⟩
  · unfold Layout.Spaced
    simp only [ends566565,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Touches Near
    simp only [ends566565,Set.mem_ofPred_eq]
    decide +kernel
  · unfold First Twin Layout.Joined Near
    simp only [ends566565,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Order Forward Near
    simp only [ends566565,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Twin Layout.Joined
    simp only [ends566565,Set.mem_ofPred_eq]
    decide +kernel
  unfold Flanks Near
  simp only [ends566565,Set.mem_ofPred_eq]
  decide +kernel

end Flood

end
end FourColor.Augment.Local.Port.Height
