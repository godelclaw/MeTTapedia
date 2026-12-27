import MettapediaFourColor.LocalPortFloodForce

/-!
# Failure of both orientations forces the same opposite pair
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

theorem hex_bridge (surf : Surface H) (low : ∀ i, H.degree i ≤ 6)
    (pl : PlanarCuts (Wheel.puncture H d.fst) rim) (no : ¬Nonempty (H.Coloring Color)) :
    Bridge H hole rim 3 9 := by
  by_contra off
  have left := force_contact geo d deg s surf low pl no east_test hex_east east_checks off
  have right := force_contact geo d deg s surf low pl no west_test hex_west west_checks off
  have skip {i j : Fin 11} (gap : ¬Near i j) : ¬H.Adj (rim i) (rim j) := by
    intro e
    rcases hex.consecutive geo d deg s hex_order _ _ e with f|f
    · exact gap (.inr f.symm)
    exact gap (.inl f.symm)
  have g := band geo d deg s hex_order
  have f : ¬Near (0 : Fin 11) 7 := by unfold Near; decide
  have x := noncrossing_contacts g pl (by decide : (0 : Fin 11) < 1)
    (by decide : (1 : Fin 11) < 5) (by decide : (5 : Fin 11) < 7)
    (skip f) (skip (by unfold Near; decide)) left right
  obtain ⟨v,m,e,t⟩ := x
  have q : Quick hex 0 7 := by unfold Quick Arc Near Layout.Joined; decide +kernel
  obtain ⟨j,l,r,_⟩ := g.shortcut (square geo) (across geo) (by decide)
    (skip f) (close_of_quick geo d deg s hex_order q) m e t
  exact (show ¬ Arc (0 : Fin 11) 7 by unfold Arc Near; decide) ⟨j,l,r⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
