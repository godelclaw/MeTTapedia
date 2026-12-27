import MettapediaFourColor.LocalPortFloodOrigin
import MettapediaFourColor.LocalPortHats

/-!
# Read the supplied seam colours in the coordinates of the crown repair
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
set_option maxSynthPendingDepth 10

theorem decagon_ready {w : Word 10} (h : Crown.Filled (fun i => w (i + 1))) :
    decagon.Ready w := by
  obtain ⟨c,x,ok⟩ := h
  refine ⟨c,x,fun i => ⟨(ok i).1,(ok i).2.1,fun t => ?_⟩⟩
  have slots : ∀ i : Fin 5, ∀ t : Fin 3,
      decagon.slot i t.val = Crown.middle i - 1 + 1 ∨
      decagon.slot i t.val = Crown.middle i + 1 ∨
      decagon.slot i t.val = Crown.middle i + 1 + 1 := by decide +kernel
  obtain ⟨_,_,a,b,d⟩ := ok i
  rcases slots i t with f|f|f <;> rw [f]
  · exact a
  · exact b
  exact d

theorem tied_route {w : Word 10} (ok : Proper w) {c : Ink}
    (tie : ∀ i, EvenSite i → w i = c) : Reaches decagon.Ready w := by
  let v : Word 10 := fun i => w (i+1)
  have hats : Crown.Hats v c := fun i => tie _
    ((show ∀ j, EvenSite (Crown.middle j + 1 + 1) by unfold EvenSite; decide +kernel) i)
  have proper : Proper v := fun i => ok (i+1)
  intro W _ H z dv p hp hw
  obtain ⟨q,path,u⟩ := Crown.hats proper hats (shift_divides dv 1) p hp
    (funext fun i => congrFun hw (i+1))
  exact ⟨q,path,decagon_ready u⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
