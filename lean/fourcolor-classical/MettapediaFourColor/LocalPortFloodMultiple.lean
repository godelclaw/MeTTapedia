import MettapediaFourColor.LocalPortFloodSoloGap

/-!
# Distinct high faces accessible along two steps and a contact
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Wheel

def ExposedHigh (H : SimpleGraph W) [H.LocallyFinite] (x v : W) :=
  7 ≤ H.degree v ∧ ∃ i j, H.Adj x i ∧ H.Adj i j ∧ j ∉ Wheel.core H x ∧ H.Adj j v

def Multiple (H : SimpleGraph W) [H.LocallyFinite] (x : W) :=
  (∃ v, ExposedHigh H x v ∧ 8 ≤ H.degree v) ∨
    ∃ v w, v ≠ w ∧ ExposedHigh H x v ∧ ExposedHigh H x w

variable [H.LocallyFinite]

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open EvenWheelBoundaryReading
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {n k : ℕ} [NeZero k] {L : Layout n k}
  [Finite W] {R : Data H}
  (geo : WheelGeometricDomain.Data R) (d : H.Dart)
  (deg : H.degree d.fst = n + 5)
  (s : ∀ i : Index n, H.degree (petal R d (-i)) = L.width i + 4)
  (ord : L.Ordered)

local notation "ring" => L.z geo d deg s ord

theorem only_seven (low : SmallBall H 2 d.fst) (one : ¬Multiple H d.fst) :
    ∃ v, Solo H ring v := by
  have exposed (i) (w) (edge : H.Adj (ring i) w) (high : 7 ≤ H.degree w) :
      ExposedHigh H d.fst w := by
    obtain ⟨away,u,e,f⟩ := L.outermost geo d deg s ord i
    exact ⟨high,u,ring i,e,f,away,edge⟩
  by_cases any : ∃ v, ExposedHigh H d.fst v
  · obtain ⟨v,hv⟩ := any
    refine ⟨v,Nat.le_of_not_gt (fun big => one (.inl ⟨v,hv,big⟩)),?_⟩
    intro i w edge high
    by_contra ne
    exact one (.inr ⟨w,v,ne,exposed i w edge high,hv⟩)
  exact ⟨d.fst,Nat.le_trans low.here (by decide),fun i w edge high =>
    (any ⟨w,exposed i w edge high⟩).elim⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
