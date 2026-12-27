import MettapediaFourColor.LocalPortFloodJoinedGain

/-!
# The seam between two consecutive hexagons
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


def rim56655 : Layout 0 7 := ⟨![1, 2, 2, 1, 1], ![0, 1, 3, 5, 6]⟩
def ends56655 : Set (Fin 7) := {i | i = 0 ∨ i = 3 ∨ i = 5}

theorem order56655 : rim56655.Ordered := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  constructor
  · have inj : ∀ i j : rim56655.Owner,
        rim56655.place i = rim56655.place j → i = j := by decide +kernel
    exact fun {i j} => inj i j
  · unfold Function.Surjective
    decide +kernel


def rim56656 : Layout 0 8 := ⟨![1, 2, 2, 1, 2], ![0, 1, 3, 5, 6]⟩
def ends56656 : Set (Fin 8) := {i | i = 0 ∨ i = 3 ∨ i = 5}

theorem order56656 : rim56656.Ordered := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  constructor
  · have inj : ∀ i j : rim56656.Owner,
        rim56656.place i = rim56656.place j → i = j := by decide +kernel
    exact fun {i j} => inj i j
  · unfold Function.Surjective
    decide +kernel


def rim566555 : Layout 1 8 := ⟨![1, 2, 2, 1, 1, 1], ![0, 1, 3, 5, 6, 7]⟩
def ends566555 : Set (Fin 8) := {i | i = 0 ∨ i = 3 ∨ i = 5}

theorem order566555 : rim566555.Ordered := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  constructor
  · have inj : ∀ i j : rim566555.Owner,
        rim566555.place i = rim566555.place j → i = j := by decide +kernel
    exact fun {i j} => inj i j
  · unfold Function.Surjective
    decide +kernel

theorem third566555 (play : rim566555.Strategy ends566555) : Tie rim566555 ends566555 := by
  refine OptionAt.tie ⟨⟨?_,?_,?_,Fin.val,?_⟩,?_,?_,play⟩
  · unfold Layout.Spaced
    simp only [ends566555,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Touches Near
    simp only [ends566555,Set.mem_ofPred_eq]
    decide +kernel
  · unfold First Twin Layout.Joined Near
    simp only [ends566555,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Order Forward Near
    simp only [ends566555,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Twin Layout.Joined
    simp only [ends566555,Set.mem_ofPred_eq]
    decide +kernel
  unfold Flanks Near
  simp only [ends566555,Set.mem_ofPred_eq]
  decide +kernel

def rim566655 : Layout 1 9 := ⟨![1, 2, 2, 2, 1, 1], ![0, 1, 3, 5, 7, 8]⟩
def ends566655 : Set (Fin 9) := {i | i = 0 ∨ i = 3 ∨ i = 5 ∨ i = 7}

theorem order566655 : rim566655.Ordered := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  constructor
  · have inj : ∀ i j : rim566655.Owner,
        rim566655.place i = rim566655.place j → i = j := by decide +kernel
    exact fun {i j} => inj i j
  · unfold Function.Surjective
    decide +kernel

theorem third566655 (play : rim566655.Strategy ends566655) : Tie rim566655 ends566655 := by
  refine OptionAt.tie ⟨⟨?_,?_,?_,Fin.val,?_⟩,?_,?_,play⟩
  · unfold Layout.Spaced
    simp only [ends566655,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Touches Near
    simp only [ends566655,Set.mem_ofPred_eq]
    decide +kernel
  · unfold First Twin Layout.Joined Near
    simp only [ends566655,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Order Forward Near
    simp only [ends566655,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Twin Layout.Joined
    simp only [ends566655,Set.mem_ofPred_eq]
    decide +kernel
  unfold Flanks Near
  simp only [ends566655,Set.mem_ofPred_eq]
  decide +kernel

end Flood

end
end FourColor.Augment.Local.Port.Height
