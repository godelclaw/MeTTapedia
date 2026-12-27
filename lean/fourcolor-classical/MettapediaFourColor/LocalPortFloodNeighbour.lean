import MettapediaFourColor.LocalPortFloodDecagon

/-!
# Two neighbouring petals cannot both require opposite paths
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
  (deg : H.degree d.fst = 5)
  (s : ∀ i : Index 0, H.degree (petal R d (-i)) = 6)

local notation "rim" => decagon.z geo d deg s decagon_order
local notation "hole" => Wheel.core H d.fst
local notation "ray" => fun i : Index 0 => petal R d (-i)

theorem decagon_wing {i j : Index 0} {y b : Fin 10}
    (ij : -j = -i + 1 ∨ -i = -j + 1)
    (hy : decagon.Joined i y) (xy : decagon.Joined j y)
    (xb : decagon.Joined j b) (yb : Near y b) (hb : ¬decagon.Joined i b) :
    Wing H d.fst (ray i) (rim b) := by
  have B := decagon_band geo d deg s
  refine ⟨?_,ray j,rim y,?_,joined geo d deg s decagon_order hy,
    petal_adjacent R d (-j),fun eq => B.outer _ (.inl eq),
    joined geo d deg s decagon_order xy,joined geo d deg s decagon_order xb,B.edge yb⟩
  · rintro (eq|e)
    · exact B.outer b (.inr (eq.symm ▸ petal_adjacent R d (-i)))
    exact hb (through geo d deg s e)
  exact (petal_edge_iff R d geo.cyclic (n := 0) deg geo.triangular geo.triangle_facial _ _).mpr ij

theorem neighbouring (pl : PlanarCuts (Wheel.puncture H d.fst) rim) (low : ∀ i, H.degree i ≤ 6)
    (l : Demand H d.fst (ray 1)) (r : Demand H d.fst (ray 2)) : False := by
  have B := decagon_band geo d deg s
  apply two_jumps B (square geo) (decagon_induced geo d deg s) pl low
  · apply disjoint_bridge geo d deg s (by unfold Layout.Joined; decide +kernel)
    apply l _ _ _ _ (B.inj.ne (by decide))
    · apply decagon_wing geo d deg s (j := 0) (y := 2) <;>
        first | decide | unfold Layout.Joined; decide +kernel | unfold Near; decide
    apply decagon_wing geo d deg s (j := 2) (y := 4) <;>
      first | decide | unfold Layout.Joined; decide +kernel | unfold Near; decide
  apply disjoint_bridge geo d deg s (by unfold Layout.Joined; decide +kernel)
  apply r _ _ _ _ (B.inj.ne (by decide))
  · apply decagon_wing geo d deg s (j := 1) (y := 4) <;>
      first | decide | unfold Layout.Joined; decide +kernel | unfold Near; decide
  apply decagon_wing geo d deg s (j := 3) (y := 6) <;>
    first | decide | unfold Layout.Joined; decide +kernel | unfold Near; decide

end Flood

end
end FourColor.Augment.Local.Port.Height
