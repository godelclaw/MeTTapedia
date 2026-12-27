import MettapediaFourColor.LocalPortFloodLongRun

/-!
# An arbitrarily placed common seam between long petals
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
open EvenWheelBoundaryReading Fin.NatCast
open Crown (ink)
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open PhysicalKempeBoundary

variable [Finite W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R)

theorem long_play {n : ℕ} (d : H.Dart) {s y v : W}
    (size : H.degree d.fst = n + 5)
    (profile : AcrossTwo (fun i : Index n => H.degree (petal R d (-i))))
    (a : H.Adj d.fst s) (b : H.Adj d.fst y) (c : s ≠ y)
    (l : H.degree s = 6) (r : H.degree y = 6)
    (e : H.Adj s v) (f : H.Adj y v) (far : v ∉ Wheel.core H d.fst)
    (ball : ExceptBall H v 3 d.fst) (surf : Surface H) (fields : WheelFields H)
    (dv : ∀ {k} [NeZero k] (L : Layout n k)
      (w : ∀ i, H.degree (petal R d (-i)) = L.width i + 4)
      (ord : L.Ordered), Divides (Wheel.puncture H d.fst) (L.z geo d size w ord)) :
    Nonempty (H.Coloring Color) := by
  obtain ⟨k,inst,L,ord,cover,w⟩ := profile
  obtain ⟨i,rfl⟩ : ∃ i : Index n, petal R d i = s := WheelNeighborhood.covers R d geo.cyclic size a
  obtain ⟨j,rfl⟩ : ∃ j : Index n, petal R d j = y := WheelNeighborhood.covers R d geo.cyclic size b
  obtain ⟨t,h⟩ := L.seen geo d size w ord (-i) (by rwa [neg_neg]) far
  obtain ⟨u,m⟩ := L.seen geo d size w ord (-j) (by rwa [neg_neg]) far
  have eq := L.separate geo d size w ord (h.trans m.symm)
  have wide (i : Index n) (len : H.degree (petal R d i) = 6) : L.width (-i) = 2 := by
    have r : H.degree (petal R d (- -i)) = L.width (-i)+4 := w (-i)
    rw [neg_neg,len] at r
    omega
  obtain ⟨A,test,pin⟩ := cover (-i) (-j) _ (fun h => c (congrArg (petal R d) (neg_injective h)))
    (wide i l) (wide j r) ⟨t,rfl⟩ ⟨u,eq.symm⟩
  obtain ⟨p,_⟩ := tie_wheel geo d size w ord surf fields ball test pin h (dv L w ord)
  exact ⟨p⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
