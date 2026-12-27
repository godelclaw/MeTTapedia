import MettapediaFourColor.LocalPortFloodNearFlags

/-!
# The one gap repair needs low degree only on its own rim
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


open Rim56566 PhysicalKempeBoundary

variable [Finite W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R) (d : H.Dart)
  (deg : H.degree d.fst = 5)
  (s : ∀ i : Index 0, H.degree (petal R d (-i)) = shell.width i + 4)

local notation "ring" => shell.z geo d deg s order

theorem distant_gap (surf : Surface H) (space : ¬CrowdedHigh H) (small : SmallBall H 3 d.fst)
    (divide : Divides (Wheel.puncture H d.fst) ring) :
    ∃ full : H.Coloring Color, ∃ p q,
      Vertex.Proper (Wheel.puncture H d.fst) p ∧ (∃ c, shell.Entry pick (p ∘ ring) c) ∧
      Vertex.Route (Wheel.puncture H d.fst) p q ∧
      ∀ v ∉ Wheel.core H d.fst, palette (full v) = q v := by
  classical
  let _ := Fintype.ofFinite W
  have gap : Layout.Spaced {i | twoApart i} := by
    unfold Layout.Spaced
    simp only [Set.mem_ofPred_eq,twoApart]
    decide +kernel
  have pins : ∀ i, twoApart i → Twin shell i := by
    unfold twoApart Twin Layout.Joined
    decide +kernel
  have sides : Flanks twoApart := by
    unfold Flanks twoApart Near
    decide +kernel
  have low (i) := (rim_small geo d deg s order small i).here
  obtain ⟨_,f⟩ := twoApart_pattern.order
  obtain ⟨p,old⟩ := begin_wheel geo d deg s order surf low
    (clear_rim geo d deg s order space small _)
    gap twoApart_pattern.early pins sides (fun _ m _ => m) f
  exact finish_gap geo d deg s order surf low twoApart_pattern old solve divide

end Flood

end
end FourColor.Augment.Local.Port.Height
