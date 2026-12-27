import MettapediaFourColor.LocalPortFloodOpposite

/-!
# Failure of one orientation forces a two-edge exterior path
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

omit [Finite W] [H.LocallyFinite] in
theorem opposed_bridge {z : Fin 11 → W} {v : W} {a b i j : Fin 11}
    (f : Bridge H (Wheel.core H v) z i j) (e : Opposed a b i j) :
    Bridge H (Wheel.core H v) z a b := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact f
  exact f.flip

theorem force_contact (surf : Surface H) (low : ∀ i, H.degree i ≤ 6)
    (pl : PlanarCuts (Wheel.puncture H d.fst) rim) (no : ¬Nonempty (H.Coloring Color))
    {A : Set (Fin 11)} {a b : Fin 11}
    (test : Test hex A) (use : hex.Strategy A) (check : Checks A a b)
    (off : ¬ Bridge H hole rim 3 9) :
    Bridge H hole rim a b := by
  by_contra miss
  have short : Short H hole rim (· ∈ A) := by
    intro i p j q diff link
    rcases check i p j q diff with e|e|e
    · exact (off (opposed_bridge link e)).elim
    · exact (miss (opposed_bridge link e)).elim
    exact close_of_quick geo d deg s hex_order e
  obtain ⟨c,_⟩ := test_wheel geo d deg s hex_order surf (fun i _ => low i)
    test short use pl.divides
  exact no ⟨c⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
