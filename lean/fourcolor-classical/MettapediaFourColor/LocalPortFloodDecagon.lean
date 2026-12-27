import MettapediaFourColor.LocalPortFloodDemand

/-!
# The decagon around a pentagon with hexagonal neighbours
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
def decagon : Layout 0 10 := ⟨fun _ => 2, ![0,2,4,6,8]⟩

theorem decagon_order : decagon.Ordered := by
  let u : Index 0 → ℕ := fun _ => 2
  have fit : Row.Fits u 10 := by constructor <;> unfold u <;> decide +kernel
  have eq : ∀ i, (Row.shell u 10).start i = decagon.start i := by unfold u; decide +kernel
  exact (show Row.shell u 10 = decagon from congrArg (Layout.mk u) (funext eq)) ▸ Row.ordered fit

variable
  [Finite W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R) (d : H.Dart)
  (deg : H.degree d.fst = 5)
  (s : ∀ i : Index 0, H.degree (petal R d (-i)) = 6)

local notation "rim" => decagon.z geo d deg s decagon_order
local notation "hole" => Wheel.core H d.fst
local notation "ray" => fun i : Index 0 => petal R d (-i)

theorem decagon_band : Band H hole rim := band geo d deg (L := decagon) s decagon_order

theorem decagon_induced : Induced H rim := by
  intro i j e
  rcases decagon.consecutive geo d deg s decagon_order i j e with f|f
  · exact .inr f.symm
  exact .inl f.symm

theorem through {i : Index 0} {x : Fin 10} (e : H.Adj (ray i) (rim x)) :
    decagon.Joined i x := by
  obtain ⟨t,h⟩ := decagon.seen geo d deg s decagon_order i e ((decagon_band geo d deg s).outer x)
  exact ⟨t,decagon.separate geo d deg s decagon_order h⟩

theorem disjoint_bridge {i j : Fin 10}
    (separate : ∀ k, decagon.Joined k i → ¬decagon.Joined k j)
    (link : ∃ v, H.Adj (rim i) v ∧ H.Adj (rim j) v) : Bridge H hole rim i j := by
  obtain ⟨v,a,b⟩ := link
  refine ⟨v,?_,a,b⟩
  rintro (e|e)
  · exact (decagon_band geo d deg s).outer i (.inr (e ▸ a.symm))
  obtain ⟨k,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic deg e
  exact separate (-k) (through geo d deg s (i := -k) (by simp only [neg_neg]; exact a.symm))
    (through geo d deg s (i := -k) (by simp only [neg_neg]; exact b.symm))

end Flood

end
end FourColor.Augment.Local.Port.Height
