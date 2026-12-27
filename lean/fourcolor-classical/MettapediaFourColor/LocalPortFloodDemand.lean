import MettapediaFourColor.LocalPortFloodWing

/-!
# Passing the obstruction through an adjacent hexagon
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Wheel
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable
  [Finite W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R) (d : H.Dart)
  (deg : H.degree d.fst = 6)
  (s : ∀ i : Index 1, H.degree (petal R d (-i)) = hex.width i + 4)

local notation "rim" => hex.z geo d deg s hex_order
local notation "hole" => Wheel.core H d.fst

def Demand (H : SimpleGraph W) (p h : W) :=
  ∀ a b, Wing H p h a → Wing H p h b → a ≠ b → ∃ v, H.Adj a v ∧ H.Adj b v

include geo deg s in
theorem hex_demand (surf : Surface H) (low : ∀ i, H.degree i ≤ 6)
    (pl : PlanarCuts (Wheel.puncture H d.fst) rim) (no : ¬Nonempty (H.Coloring Color)) :
    Demand H d.snd d.fst := by
  obtain ⟨v,_,x,y⟩ := hex_bridge geo d deg s surf low pl no
  intro a b l r diff
  rcases wing_site geo d deg s l with e|e <;> rcases wing_site geo d deg s r with f|f
  · exact (diff (e.trans f.symm)).elim
  · exact ⟨v,e.symm ▸ x,f.symm ▸ y⟩
  · exact ⟨v,e.symm ▸ y,f.symm ▸ x⟩
  exact (diff (e.trans f.symm)).elim

end Flood

end
end FourColor.Augment.Local.Port.Height
