import MettapediaFourColor.LocalPortFloodRebase

/-!
# Anchoring the 565566 and 566556 hexagons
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

def rim565566 : Layout 1 9 := ⟨![1, 2, 1, 1, 2, 2], ![0, 1, 3, 4, 5, 7]⟩
def ends565566 : Set (Fin 9) := {i | i = 0 ∨ i = 3 ∨ i = 5 ∨ i = 7}

private theorem ribbon565566 : Ribbon.Profile rim565566.width 9 := by
  refine ⟨⟨⟨?_,?_⟩,rfl,rfl,rfl,?_⟩,rfl⟩ <;> decide +kernel

theorem read565566 : Row.shell rim565566.width 9 = rim565566 := by
  have eq : ∀ i, (Row.shell rim565566.width 9).start i = rim565566.start i := by decide +kernel
  exact congrArg (Layout.mk rim565566.width) (funext eq)

theorem order565566 : rim565566.Ordered := read565566 ▸ Row.ordered ribbon565566.fits

theorem play565566 : rim565566.Strategy ends565566 := by
  have e : ends565566 = Ribbon.marks 9 := Set.ext (by
    simp only [ends565566,Ribbon.marks,Set.mem_ofPred_eq]
    decide +kernel)
  rw [e,← read565566]
  exact Ribbon.strategy (Ribbon.read_band ribbon565566)

theorem anchor565566 (play : rim565566.Strategy ends565566) : FromZero rim565566 := by
  refine ⟨ends565566,⟨⟨?_,?_,?_,Fin.val,?_⟩,?_,?_,play⟩,Or.inl rfl⟩
  · unfold Layout.Spaced
    simp only [ends565566,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Touches Near
    simp only [ends565566,Set.mem_ofPred_eq]
    decide +kernel
  · unfold First Twin Layout.Joined Near
    simp only [ends565566,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Order Forward Near
    simp only [ends565566,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Twin Layout.Joined
    simp only [ends565566,Set.mem_ofPred_eq]
    decide +kernel
  unfold Flanks Near
  simp only [ends565566,Set.mem_ofPred_eq]
  decide +kernel

def rim566556 : Layout 1 9 := ⟨![1, 2, 2, 1, 1, 2], ![0, 1, 3, 5, 6, 7]⟩
def ends566556 : Set (Fin 9) := {i | i = 0 ∨ i = 3 ∨ i = 5 ∨ i = 7}

private theorem ribbon566556 : Ribbon.Profile rim566556.width 9 := by
  refine ⟨⟨⟨?_,?_⟩,rfl,rfl,rfl,?_⟩,rfl⟩ <;> decide +kernel

theorem read566556 : Row.shell rim566556.width 9 = rim566556 := by
  have eq : ∀ i, (Row.shell rim566556.width 9).start i = rim566556.start i := by decide +kernel
  exact congrArg (Layout.mk rim566556.width) (funext eq)

theorem order566556 : rim566556.Ordered := read566556 ▸ Row.ordered ribbon566556.fits

theorem play566556 : rim566556.Strategy ends566556 := by
  have e : ends566556 = Ribbon.marks 9 := Set.ext (by
    simp only [ends566556,Ribbon.marks,Set.mem_ofPred_eq]
    decide +kernel)
  rw [e,← read566556]
  exact Ribbon.strategy (Ribbon.read_band ribbon566556)

theorem anchor566556 (play : rim566556.Strategy ends566556) : FromZero rim566556 := by
  refine ⟨ends566556,⟨⟨?_,?_,?_,Fin.val,?_⟩,?_,?_,play⟩,Or.inl rfl⟩
  · unfold Layout.Spaced
    simp only [ends566556,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Touches Near
    simp only [ends566556,Set.mem_ofPred_eq]
    decide +kernel
  · unfold First Twin Layout.Joined Near
    simp only [ends566556,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Order Forward Near
    simp only [ends566556,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Twin Layout.Joined
    simp only [ends566556,Set.mem_ofPred_eq]
    decide +kernel
  unfold Flanks Near
  simp only [ends566556,Set.mem_ofPred_eq]
  decide +kernel

end Flood

end
end FourColor.Augment.Local.Port.Height
