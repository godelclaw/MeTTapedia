import MettapediaFourColor.LocalPortFloodExact

/-!
# One unmarked petal can enforce the exact entry condition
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

structure Opening (L : Layout n k) (B : Set (Index n)) (T : Fin k → Prop) : Prop where
  choice : ∀ i, T i ↔ Marks L B i
  gap : ∃ r a x b, Gap L T r a x b
  early : First L T
  near : Paths L T
  order : ∃ h, Order T h

theorem separated_pins (allow : L.Allowed B) (pick : Opening L B T) :
    Sparse H (L.z geo d deg s ord) T := by
  have put {i} (m : T i) : L.z geo d deg s ord i ∈ L.selected geo d deg s ord B := by
    obtain ⟨j,e,rfl⟩ := (pick.choice i).mp m
    exact ⟨_,e,rfl⟩
  exact fun _ l _ r => (L.layer geo d deg s ord allow).independent _ (put l) _ (put r)

theorem finish_gap [Fintype W] (surf : Surface H) (low : ∀ i, H.degree (L.z geo d deg s ord i) ≤ 6)
    (pick : Opening L B T) {q : W → Ink}
    (old : Holds H (Support (Wheel.core H d.fst) (L.z geo d deg s ord) T)
      (Ports (Wheel.core H d.fst)) q)
    (solve : L.Solves B) (divide : Divides (Wheel.puncture H d.fst) (L.z geo d deg s ord)) :
    ∃ full : H.Coloring Color, ∃ p q,
      Vertex.Proper (Wheel.puncture H d.fst) p ∧ (∃ c, L.Entry B (p ∘ L.z geo d deg s ord) c) ∧
      Vertex.Route (Wheel.puncture H d.fst) p q ∧
      ∀ v ∉ Wheel.core H d.fst, palette (full v) = q v := by
  classical
  have inside (i) : ∃ t ∈ Wheel.core H d.fst, H.Adj (L.z geo d deg s ord i) t := by
    obtain ⟨_,v,e,f⟩ := L.outermost geo d deg s ord i
    exact ⟨v,.inr e,f.symm⟩
  obtain ⟨r,a,x,b,u⟩ := pick.gap
  obtain ⟨p,ok,c,e⟩ := exact_field geo d deg s ord surf.planar low
    (extend_link (connected_core H d.fst) inside T) u old
  have entry : L.Entry B (p ∘ L.z geo d deg s ord) c :=
    fun i => (e i).trans (pick.choice i)
  have proper : Vertex.Proper (Wheel.puncture H d.fst) p :=
    fun {_ _} g => ok.1 g.2.2 (port_iff.mpr g.1) (port_iff.mpr g.2.1)
  obtain ⟨q,r,t⟩ := solve _ (L.proper geo d deg s ord proper) _ entry divide p proper rfl
  obtain ⟨full,agrees⟩ := L.restore geo d deg s ord (Vertex.route_proper proper r) t
  exact ⟨full,p,q,proper,⟨c,entry⟩,r,agrees⟩

theorem gap_wheel (surf : Surface H) (low : ∀ i, H.degree i ≤ 6)
    (pick : Opening L B T) (allow : L.Allowed B)
    (solve : L.Solves B) (divide : Divides (Wheel.puncture H d.fst) (L.z geo d deg s ord)) :
    ∃ full : H.Coloring Color, ∃ p q,
      Vertex.Proper (Wheel.puncture H d.fst) p ∧ (∃ c, L.Entry B (p ∘ L.z geo d deg s ord) c) ∧
      Vertex.Route (Wheel.puncture H d.fst) p q ∧
      ∀ v ∉ Wheel.core H d.fst, palette (full v) = q v := by
  classical
  let _ := Fintype.ofFinite W
  have inside (i) : ∃ t ∈ Wheel.core H d.fst, H.Adj (L.z geo d deg s ord i) t := by
    obtain ⟨_,v,e,f⟩ := L.outermost geo d deg s ord i
    exact ⟨v,.inr e,f.symm⟩
  have pair (i) (m : i ∈ Wheel.core H d.fst) : ∃ j ∈ Wheel.core H d.fst, H.Adj i j := by
    rcases m with v|v
    · exact ⟨_,.inr d.adj,v.symm ▸ d.adj⟩
    exact ⟨_,.inl rfl,v.symm⟩
  obtain ⟨h,f⟩ := pick.order
  obtain ⟨q,old⟩ := (band geo d deg s ord).initial surf.planar surf.connected surf.around
    surf.twice (square geo) (across geo) (fun i _ _ => low i) (connected_core H d.fst)
    inside pair (separated_pins geo d deg s ord allow pick) (launch geo d deg s ord pick.early)
    (paths geo d deg s ord pick.near) f
  exact finish_gap geo d deg s ord surf (fun _ => low _) pick old solve divide

end Flood

end
end FourColor.Augment.Local.Port.Height
