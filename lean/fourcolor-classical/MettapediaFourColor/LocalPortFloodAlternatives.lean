import MettapediaFourColor.LocalPortFloodFlip

/-!
# One of two orientations supplies a whole colouring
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

structure OptionAt (L : Layout n k) (A : Set (Fin k)) : Prop where
  test : Test L A
  pins : ∀ i ∈ A, Twin L i
  sides : Flanks (· ∈ A)
  strategy : L.Strategy A

def Alternatives (L : Layout n k) :=
  ∃ A B, OptionAt L A ∧ OptionAt L B ∧
    ∀ {X : Type} (R : SimpleGraph X) (z : Fin k → X) (v : X),
      ¬Clasp R z (· ∈ A) v ∨ ¬Clasp R z (· ∈ B) v

theorem solo_wheel {v : W} (surf : Surface H) (fields : WheelFields H)
    (low : SmallBall H 2 d.fst) (solo : Solo H ring v) (options : Alternatives L)
    (dv : Divides (Wheel.puncture H d.fst) ring) :
    ∃ full : H.Coloring Color, ∃ p q,
      Vertex.Proper (Wheel.puncture H d.fst) p ∧
      Vertex.Route (Wheel.puncture H d.fst) p q ∧
      ∀ w ∉ hole, palette (full w) = q w := by
  classical
  let _ := Fintype.ofFinite W
  have act {M : Set (Fin k)} (test : OptionAt L M) (off : ¬Clasp H ring (· ∈ M) v) :
      ∃ full : H.Coloring Color, ∃ p q,
        Vertex.Proper (Wheel.puncture H d.fst) p ∧
        Vertex.Route (Wheel.puncture H d.fst) p q ∧
        ∀ w ∉ hole, palette (full w) = q w := by
    obtain ⟨_,f⟩ := test.test.order
    have start := start_solo geo d deg s ord surf
      (low_two geo d deg s ord low) fields solo off
      test.test.gap test.test.early test.pins test.sides f
    obtain ⟨p,q,r,t,_,u,c⟩ := finish_ties geo d deg s ord start
      test.test test.strategy dv
    exact ⟨p,q,r,t,u,c⟩
  obtain ⟨M,N,p,q,r⟩ := options
  exact (r H ring v).elim (act p) (act q)

end Flood

end
end FourColor.Augment.Local.Port.Height
