import MettapediaFourColor.LocalPortFloodAllShort

/-!
# Reconstruction with a common colour and an exceptional seam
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

theorem tie_wheel {v : W} (surf : Surface H) (fields : WheelFields H)
    (small : ExceptBall H v 3 d.fst) (test : Tie L A)
    {j : Fin k} (atPin : j ∈ A) (hit : ring j = v)
    (dv : Divides (Wheel.puncture H d.fst) ring) :
    ∃ full : H.Coloring Color, ∃ p q,
      Vertex.Proper (Wheel.puncture H d.fst) p ∧
      Vertex.Route (Wheel.puncture H d.fst) p q ∧
      ∀ w ∉ hole, palette (full w) = q w := by
  classical
  let _ := Fintype.ofFinite W
  have only (i : Fin k) (h : Hot H ring i) : i = j := by
    obtain ⟨_,u,e,f⟩ := L.outermost geo d deg s ord i
    have ball := (small.step e).step f
    rcases h with t|⟨w,l,ext,t⟩
    · exact L.separate geo d deg s ord ((ball.here t).trans hit.symm)
    exact (ext ⟨j,hit.trans ((ball.step l).here t).symm⟩).elim
  have low (i : Fin k) (h : i ∉ A) : H.degree (ring i) ≤ 6 := by
    apply Nat.le_of_not_gt
    intro hi
    exact h ((only i (.inl hi)).symm ▸ atPin)
  have clear : ¬BlockedEnds H ring (· ∈ A) := by
    intro h
    obtain ⟨i,k,ne,a,b⟩ := h.two
    exact ne ((only i a).trans (only k b).symm)
  obtain ⟨_,f⟩ := test.order
  have start := start_ends geo d deg s ord surf low fields clear
    test.gap test.early test.pins test.sides f
  obtain ⟨p,ok⟩ := start
  let B := band geo d deg s ord
  have name (i) (t : i ∈ A) : (p ∘ ring) i = p d.fst :=
    ok.2 (B.pinned.mpr t) (.inl (.inl rfl))
  have proper : Vertex.Proper (Wheel.puncture H d.fst) p :=
    fun {_ _} g => ok.1 g.2.2 (port_iff.mpr g.1) (port_iff.mpr g.2.1)
  obtain ⟨q,r,t⟩ := test.play _ (L.proper geo d deg s ord proper) _ name dv p proper rfl
  obtain ⟨full,agrees⟩ := L.restore geo d deg s ord (Vertex.route_proper proper r) t
  exact ⟨full,p,q,proper,r,agrees⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
