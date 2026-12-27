import MettapediaFourColor.LocalPortFloodPentagon

/-!
# Read a wheel as a hole with a cyclically ordered boundary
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


theorem band : Band H (Wheel.core H d.fst) (L.z geo d deg s ord) where
  inj := L.separate geo d deg s ord
  outer j := (L.outermost geo d deg s ord j).1
  edge := by
    have step (i : Fin k) : H.Adj (L.z geo d deg s ord i) (L.z geo d deg s ord (i+1)) := by
      obtain ⟨_,h⟩ := L.forward geo d deg s ord i
      exact (Corner.rotate R geo.triangular h).1.symm
    rintro i j (e|e)
    · rw [← e]; exact step _
    rw [← e]; exact (step _).symm
  covers := by
    rintro v t (rfl'|f) e off
    · exact (off (.inr (rfl' ▸ e))).elim
    obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic deg f
    obtain ⟨j,a⟩ := L.seen geo d deg s ord (-i) (by rwa [neg_neg]) off
    exact ⟨_,a⟩
  short := by
    intro v i j m e f w
    have g := L.separate geo d deg s ord
    have fi := (L.outermost geo d deg s ord i).1
    have fj := (L.outermost geo d deg s ord j).1
    obtain ⟨t,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic deg
      (m.resolve_left (fun h => fi (.inr (h ▸ e))))
    rcases geo.triangle_facial _ _ _ e w f.symm with a|a
    · obtain ⟨r,h,u⟩ := L.backward geo d deg s ord (-t) (by rwa [neg_neg]) fi fj
      exact .inr (by rw [g h,g u])
    obtain ⟨r,h,u⟩ := L.backward geo d deg s ord (-t) (by rwa [neg_neg]) fj fi
    exact .inl (by rw [g h,g u])

end Flood

end
end FourColor.Augment.Local.Port.Height
