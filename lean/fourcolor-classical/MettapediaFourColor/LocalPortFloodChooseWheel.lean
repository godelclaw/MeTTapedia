import MettapediaFourColor.LocalPortFloodPlaysFor

/-!
# Using one good edge of the exterior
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

variable {n k : ℕ} [NeZero k] {L : Layout n k}
  [Finite W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R) (d : H.Dart)
  (deg : H.degree d.fst = n + 5)
  (s : ∀ i : Index n, H.degree (petal R d (-i)) = L.width i + 4)
  (ord : L.Ordered)
variable {B : Set (Index n)} {T : Fin k → Prop}


open PhysicalKempeBoundary

variable {A : Set (Fin k)}


local notation "ring" => L.z geo d deg s ord
local notation "hole" => Wheel.core H d.fst


theorem choose_wheel (surf : Surface H) (fields : WheelFields H)
    (low : SmallBall H 2 d.fst) (close : ¬SpreadSites H d.fst)
    (both : TwoPlays L) (dv : Divides (Wheel.puncture H d.fst) ring) :
    Nonempty (H.Coloring Color) := by
  let _ := Fintype.ofFinite W
  have go {B : Set (Fin k)} (test : OptionAt L B)
      (free : ¬BlockedEnds H ring (· ∈ B)) : Nonempty (H.Coloring Color) := by
    obtain ⟨_,f⟩ := test.test.order
    have start := start_ends geo d deg s ord surf
      (fun i _ => low_two geo d deg s ord low i) fields free test.test.gap test.test.early
      test.pins test.sides f
    obtain ⟨col,_⟩ := finish_ties geo d deg s ord start test.test test.strategy dv
    exact ⟨col⟩
  obtain ⟨only,_,_,one,two,sep⟩ := both
  exact ((hot_clique geo d deg s ord low close).alternate only
    one.test.gap two.test.gap sep).elim (go one) (go two)

end Flood

end
end FourColor.Augment.Local.Port.Height
