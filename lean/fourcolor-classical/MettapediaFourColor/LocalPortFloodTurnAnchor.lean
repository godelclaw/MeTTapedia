import MettapediaFourColor.LocalPortFloodAnchorWheel

/-!
# Turn the anchors towards a large neighbour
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

def PinsFirst (L : Layout n k) : Prop :=
  ∀ j, L.Joined 0 j → ∃ A, OptionAt L A ∧ j ∈ A

theorem OptionAt.cover (t : OptionAt L A) (z : 0 ∈ A) (sym : Flip L)
    (span : ∀ i, L.Joined 0 i → i = 0 ∨ i = 1) : PinsFirst L := by
  intro i e
  rcases span i e with rfl|rfl
  · exact ⟨A,t,z⟩
  exact ⟨flipSet A,t.reverse sym,show 1 - (1 : Fin k) ∈ A by rwa [sub_self]⟩

theorem anchor_toward {v : W} (surf : Surface H) (fields : WheelFields H)
    (small : ExceptBall H v 3 d.fst) (link : H.Adj d.snd v) (far : v ∉ hole)
    (pins : PinsFirst L) (dv : Divides (Wheel.puncture H d.fst) ring) :
    ∃ full : H.Coloring Color, ∃ p q,
      Vertex.Proper (Wheel.puncture H d.fst) p ∧
      Vertex.Route (Wheel.puncture H d.fst) p q ∧
      ∀ w ∉ hole, palette (full w) = q w := by
  obtain ⟨t,hit⟩ := L.seen geo d deg s ord (0 : Index n) (by rw [neg_zero]; exact link) far
  obtain ⟨A,test,pin⟩ := pins _ ⟨t,rfl⟩
  exact anchor_wheel geo d deg s ord surf fields small test pin hit dv

end Flood

end
end FourColor.Augment.Local.Port.Height
