import MettapediaFourColor.LocalPortFloodMirror

/-!
# A hexagon with one pentagonal neighbour admits two orders of anchoring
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
set_option synthInstance.maxSize 4096

def hexWidth : Index 1 → ℕ := ![1,2,2,2,2,2]
def hex : Layout 1 11 := ⟨hexWidth, ![0,1,3,5,7,9]⟩

theorem hex_profile : Ribbon.Profile hexWidth 11 := by
  refine ⟨⟨⟨?_,?_⟩,rfl,rfl,rfl,?_⟩,rfl⟩ <;> decide +kernel

theorem hex_read : Row.shell hexWidth 11 = hex := by
  have eq : ∀ i, (Row.shell hexWidth 11).start i = hex.start i := by decide +kernel
  exact congrArg (Layout.mk hexWidth) (funext eq)

theorem hex_order : hex.Ordered := hex_read ▸ Row.ordered hex_profile.fits

def east : Set (Fin 11) := {i | i = 0 ∨ i = 3 ∨ i = 5 ∨ i = 7 ∨ i = 9}
def west : Set (Fin 11) := {i | i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 7 ∨ i = 9}

theorem hex_east : hex.Strategy east := by
  have e : east = Ribbon.marks 11 := Set.ext (by
    simp only [east,Ribbon.marks,Set.mem_ofPred_eq]
    decide +kernel)
  rw [e,← hex_read]
  exact Ribbon.strategy (Ribbon.read_band hex_profile)

theorem hex_return {w : Word 11} (r : hex.Ready (fun i => w (1 - i))) : hex.Ready w := by
  obtain ⟨a,x,f⟩ := r
  refine ⟨a,fun i => x (-i),fun i => ⟨(f _).1,?_,?_⟩⟩
  · have eq : -(i+1)+1 = -i := by rw [neg_add,add_assoc,neg_add_cancel,add_zero]
    have adj := (f (-(i+1))).2.1
    rw [eq] at adj
    exact adj.symm
  intro t
  have flip : ∀ i j, hex.Joined i j → hex.Joined (-i) (1 - j) := by
    unfold Layout.Joined
    decide +kernel
  obtain ⟨u,h⟩ := flip i _ ⟨t,rfl⟩
  simpa only [h,sub_sub_cancel] using (f (-i)).2.2 u

theorem hex_west : hex.Strategy west := by
  intro w ok a tie
  have prop : Proper (fun i => w (1 - i)) := by
    intro i
    change w (1 - i) ≠ w (1 - (i+1))
    rw [show ∀ i : Fin 11, 1 - (i+1) = -i by decide +kernel,
      show ∀ i : Fin 11, 1 - i = -i+1 by decide +kernel]
    exact Ne.symm (ok _)
  have anchor : Layout.Takes east (fun i => w (1 - i)) a := by
    have e : ∀ i, 1 - i ∈ west ↔ i ∈ east := by
      simp only [east,west,Set.mem_ofPred_eq]
      decide +kernel
    exact fun i => (tie _).trans (e i)
  intro V _ G z cuts p use agree
  obtain ⟨q,m,r⟩ := hex_east _ prop _ anchor (mirror_disk cuts) p use
    (congrArg (fun l : Word 11 => fun i => l (1 - i)) agree)
  exact ⟨q,m,hex_return (w := q ∘ z) r⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
