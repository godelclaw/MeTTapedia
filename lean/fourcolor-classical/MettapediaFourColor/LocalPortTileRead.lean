import MettapediaFourColor.LocalPortTileParity

/-!
# Orienting the tiling for reconstruction

Anchor the wheel at the five flanked by two sixes. The geometric
rotation lists the other petals in the reverse of the order in
which the colouring path reads them.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

namespace Tile
variable {n : ℕ} {p t w : Index n → ℕ}

def widths (p : Index n → ℕ) (i : Index n) := p (-i) - 4

variable {m : ℕ} (b : Tiling p t w) (big : Tight p w m)
include b big

theorem stem (hit : 2 ≤ mult p t 0) : Stem (widths p) := by
  obtain ⟨mid,r,l⟩ := singleton b big 0 hit
  rw [zero_sub] at r
  rw [zero_add] at l
  have clear := (overlap b big 0 hit).2
  have short (i) : p i = 5 ∨ p i = 6 := or_iff_not_imp_left.mpr (six b big i)
  refine ⟨fun i => ?_,by simp [widths,mid],by simp [widths,r],by simp [widths,l],?_⟩
  · have := short (-i)
    unfold widths
    omega
  intro i ne h
  have a : -i ≠ 0 := neg_ne_zero.mpr ne
  have one := unique b big (-i) 0 a
  have yes := b.all (-i)
  have five : p (-i) = 5 := by unfold widths at h; omega
  simp only [mult,clear,c,five,↓reduceIte] at yes
  have bound : mult p t (-i) ≤ 1 := by omega
  simp only [mult,clear,c,five,↓reduceIte] at bound
  have neg1 : -(i-1) = -i+1 := by abel
  have neg2 : -(i+1) = -i-1 := by abel
  rw [widths,widths,neg1,neg2]
  have low := b.low (-i+1)
  have hi := b.low (-i-1)
  split_ifs at yes bound <;> omega

theorem ribbon (odd : m % 2 = 1) (hit : 2 ≤ mult p t 0) :
    Ribbon.Profile (widths p) (∑ i, widths p i) := by
  have even := (overlap b big 0 hit).1
  exact profile (stem b big hit) (by omega)

end Tile
end
end FourColor.Augment.Local.Port.Wheel
