import MettapediaFourColor.LocalPortFloodTriples

/-!
# Open chains on the rims of four clustered pentagon types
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
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open EvenWheelBoundaryReading
open Crown (ink)
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
def arcEight : Layout 0 8 := ⟨![1,2,2,2,1], ![0,1,3,5,7]⟩
def arcSix : Layout 0 6 := ⟨![1,1,1,1,2], ![0,1,2,3,4]⟩

def tips (k : ℕ) [NeZero k] : Set (Fin k) := {i | i = 0 ∨ i = 3}
def third (k : ℕ) [NeZero k] : Set (Fin k) := {i | i = 0 ∨ i = 3 ∨ i = 5}

theorem arcEight_order : arcEight.Ordered := by
  have H : Row.Numbered arcEight := by
    refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
    intro i
    fin_cases i <;> decide +kernel
  have h := Row.ordered H.fits
  rwa [H.eq] at h

theorem arcSix_order : arcSix.Ordered := by
  have H : Row.Numbered arcSix := by
    refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
    intro i
    fin_cases i <;> decide +kernel
  have h := Row.ordered H.fits
  rwa [H.eq] at h

variable {k : ℕ} [NeZero k] (L : Layout 0 k) (A : Set (Fin k))

structure ChainTest : Prop where
  test : Test L A
  pins : ∀ i ∈ A, Twin L i
  sides : Flanks (· ∈ A)

theorem read_marks {B : Set (Index 0)} (eq : ∀ i, L.Mark B i ↔ i ∈ A)
    (solve : L.Solves B) : L.Strategy A := by
  intro w ok a e W _ H z dv
  exact solve w ok a (fun i => (e i).trans (eq i).symm) dv

end Flood

end
end FourColor.Augment.Local.Port.Height
