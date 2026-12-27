import MettapediaFourColor.LocalPortFloodLight
import MettapediaFourColor.LocalPortFloodDistant

/-!
# One second-layer contact suffices for ordered wheels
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

theorem light_start [Fintype W] (surf : Surface H) (space : Startable H)
    (lamp : Light H d.fst) (gap : Layout.Spaced A) (early : First L (· ∈ A))
    (pins : ∀ i ∈ A, Twin L i) (sides : Flanks (· ∈ A))
    {h : Fin k → ℕ} (rank : Order (· ∈ A) h) :
    ∃ p, Holds H (Support hole ring (· ∈ A)) (Ports hole) p := by
  rcases lamp with small|⟨field,small,single⟩
  · exact begin_wheel geo d deg s ord surf (low_two geo d deg s ord small.down)
      (clear_rim geo d deg s ord space small _) gap early pins sides (fun _ m _ => m) rank
  exact start_ends geo d deg s ord surf (fun i _ => low_two geo d deg s ord small i)
    field (mt (two_sites geo d deg s ord small) single) gap early pins sides rank

theorem light_wheel (surf : Surface H) (space : Startable H) (small : Light H d.fst)
    (pick : Test L A) (pins : ∀ i ∈ A, Twin L i) (sides : Flanks (· ∈ A))
    (solve : L.Strategy A) (divide : Divides (Wheel.puncture H d.fst) ring) :
    ∃ full : H.Coloring Color, ∃ p q,
      Vertex.Proper (Wheel.puncture H d.fst) p ∧ (∃ c, Layout.Takes A (p ∘ ring) c) ∧
      Vertex.Route (Wheel.puncture H d.fst) p q ∧
      ∀ v ∉ hole, palette (full v) = q v := by
  let _ := Fintype.ofFinite W
  obtain ⟨_,f⟩ := pick.order
  exact finish_ties geo d deg s ord
    (light_start geo d deg s ord surf space small pick.gap pick.early pins sides f)
    pick solve divide

end Flood

end
end FourColor.Augment.Local.Port.Height
