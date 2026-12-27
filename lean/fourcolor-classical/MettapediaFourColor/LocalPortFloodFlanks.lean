import MettapediaFourColor.LocalPortFloodInitial

/-!
# A three-position gap on the rim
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
  [Fintype W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R) (d : H.Dart)
  (deg : H.degree d.fst = n + 5)
  (s : ∀ i : Index n, H.degree (petal R d (-i)) = L.width i + 4)
  (ord : L.Ordered)
variable {B : Set (Index n)} {T : Fin k → Prop}

/-- Both ends of the interval are shared with a second petal
and are next to a marked position. -/
def Flanked (L : Layout n k) (T : Fin k → Prop) (r : Index n) (i : Fin k) :=
  ¬T i ∧ L.Joined r i ∧ (∃ j, j ≠ r ∧ L.Joined j i) ∧ ∃ c, T c ∧ Near i c

structure Gap (L : Layout n k) (T : Fin k → Prop) (r : Index n)
    (a x b : Fin k) : Prop where
  left : Flanked L T r a
  right : Flanked L T r b
  diff : a ≠ b
  open_at : ¬T x
  ax : Near x a
  bx : Near x b
  span : ∀ i, L.Joined r i → i = a ∨ i = x ∨ i = b
  exact_marks : ∀ i, ¬T i → L.Joined r i ∨ ∃ j, T j ∧ Near i j

theorem flanked {r : Index n} {i : Fin k}
    (low : ∀ i, H.degree (L.z geo d deg s ord i) ≤ 6) (p : Flanked L T r i) :
    End H (Support (Wheel.core H d.fst) (L.z geo d deg s ord) T) (Ports (Wheel.core H d.fst))
      (petal R d (-r)) (L.z geo d deg s ord i) := by
  obtain ⟨off,f,⟨j,diff,h⟩,c,m,nc⟩ := p
  have B := band geo d deg s ord
  have other : petal R d (-j) ≠ petal R d (-r) :=
    fun e => diff (neg_injective (petal_injective R d geo.cyclic deg e))
  have miss (t : Index n) : L.z geo d deg s ord c ≠ petal R d (-t) :=
    fun e => B.outer c (.inr (e.symm ▸ petal_adjacent R d (-t)))
  refine ⟨mt B.pinned.mp off,low _,(joined geo d deg s ord f).symm,petal R d (-j),
    ?_,other,(joined geo d deg s ord h).symm,_,B.pinned.mpr m,B.edge nc,miss j,miss r⟩
  exact fun q => port_iff.mp q (.inr (petal_adjacent R d (-j)))

end Flood

end
end FourColor.Augment.Local.Port.Height
