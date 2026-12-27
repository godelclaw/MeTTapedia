import MettapediaFourColor.LocalPortFloodCore

/-!
# How a second erased neighbour propagates past one reserved position
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

/-- The neighbours remain joined after skipping any one specified vertex. -/
def Around (H : SimpleGraph W) :=
  ∀ (u t : W) (P : W → Prop),
    (∀ i j, H.Adj u i → H.Adj u j → i ≠ t → j ≠ t → H.Adj i j → P i → P j) →
    ∀ i j, H.Adj u i → H.Adj u j → i ≠ t → j ≠ t → P i → P j

def Reach (H : SimpleGraph W) (U : Finset W) (i : W) :=
  i ∉ U ∧ ∃ j ∉ U, H.Adj i j

def Twice (H : SimpleGraph W) :=
  ∀ ⦃i j⦄, H.Adj i j → ∃ u v, u ≠ v ∧ H.Adj i u ∧ H.Adj j u ∧ H.Adj i v ∧ H.Adj j v

end Flood

end
end FourColor.Augment.Local.Port.Height
