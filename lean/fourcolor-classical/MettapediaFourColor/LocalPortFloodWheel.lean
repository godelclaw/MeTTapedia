import MettapediaFourColor.LocalPortFloodPaths

/-!
# Assemble the supplied boundary and the wheel repair without a minimality premise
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


open PhysicalKempeBoundary

omit [Finite W] in
theorem connected_core (H : SimpleGraph W) (x : W) : Linked H (Wheel.core H x) := by
  intro p same i j l r
  have move {v} (m : v ∈ Wheel.core H x) : p x = p v := by
    rcases m with e|e
    · exact congrArg p e.symm
    exact same e (.inl rfl) (.inr e)
  exact (move l).symm.trans (move r)

def Marks (L : Layout n k) (B : Set (Index n)) (i : Fin k) := ∃ j ∈ B, L.start j = i

structure Pattern (L : Layout n k) (B : Set (Index n)) (T : Fin k → Prop) : Prop where
  choice : ∀ i, T i ↔ Marks L B i
  touch : Touches T
  early : First L T
  near : Paths L T
  order : ∃ h, Order T h

structure Surface (H : SimpleGraph W) : Prop where
  planar : Disks H
  connected : H.Connected
  around : Around H
  twice : Twice H

variable {B : Set (Index n)} {T : Fin k → Prop}

theorem spaced (allow : L.Allowed B) (pick : Pattern L B T) :
    Sparse H (L.z geo d deg s ord) T := by
  have put {i} (m : T i) : L.z geo d deg s ord i ∈ L.selected geo d deg s ord B := by
    obtain ⟨j,e,rfl⟩ := (pick.choice i).mp m
    exact ⟨_,e,rfl⟩
  exact fun _ l _ r => (L.layer geo d deg s ord allow).independent _ (put l) _ (put r)

theorem apply_wheel (surf : Surface H) (low : ∀ i,
    i ∉ Support (Wheel.core H d.fst) (L.z geo d deg s ord) T → H.degree i ≤ 6)
    (pick : Pattern L B T) (allow : L.Allowed B)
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
  obtain ⟨p,ok,c,e⟩ := (band geo d deg s ord).supply surf.planar surf.connected surf.around
    surf.twice (square geo) (across geo) (fun i _ => low i) (connected_core H d.fst)
    inside pair (spaced geo d deg s ord allow pick) (launch geo d deg s ord pick.early)
    (paths geo d deg s ord pick.near) f pick.touch
  have entry : L.Entry B (p ∘ L.z geo d deg s ord) c :=
    fun i => (e i).trans (pick.choice i)
  have proper : Vertex.Proper (Wheel.puncture H d.fst) p :=
    fun {_ _} g => ok.1 g.2.2 (port_iff.mpr g.1) (port_iff.mpr g.2.1)
  obtain ⟨q,r,t⟩ := solve _ (L.proper geo d deg s ord proper) _ entry divide p proper rfl
  obtain ⟨full,agrees⟩ := L.restore geo d deg s ord (Vertex.route_proper proper r) t
  exact ⟨full,p,q,proper,⟨c,entry⟩,r,agrees⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
