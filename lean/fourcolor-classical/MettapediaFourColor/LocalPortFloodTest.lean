import MettapediaFourColor.LocalPortFloodContact
import MettapediaFourColor.LocalPortRibbonRule

/-!
# An anchor test sensitive to actual exterior contacts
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

structure Test (L : Layout n k) (T : Set (Fin k)) : Prop where
  gap : Layout.Spaced T
  touch : Touches (· ∈ T)
  early : First L (· ∈ T)
  order : ∃ h, Order (· ∈ T) h

variable {A : Set (Fin k)}

theorem test_wheel (surf : Surface H) (low : ∀ i,
    i ∉ Support (Wheel.core H d.fst) (L.z geo d deg s ord) (· ∈ A) → H.degree i ≤ 6)
    (pick : Test L A)
    (short : Short H (Wheel.core H d.fst) (L.z geo d deg s ord) (· ∈ A))
    (solve : L.Strategy A) (divide : Divides (Wheel.puncture H d.fst) (L.z geo d deg s ord)) :
    ∃ full : H.Coloring Color, ∃ p q,
      Vertex.Proper (Wheel.puncture H d.fst) p ∧ (∃ c, Layout.Takes A (p ∘ L.z geo d deg s ord) c) ∧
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
    inside pair (show Sparse H (L.z geo d deg s ord) (· ∈ A) from fun i a j b =>
      (L.spaced_layer geo d deg s ord pick.gap).independent _ ⟨i,a,rfl⟩ _ ⟨j,b,rfl⟩)
    (launch geo d deg s ord pick.early)
    short f pick.touch
  have entry : Layout.Takes A (p ∘ L.z geo d deg s ord) c :=
    e
  have proper : Vertex.Proper (Wheel.puncture H d.fst) p :=
    fun {_ _} g => ok.1 g.2.2 (port_iff.mpr g.1) (port_iff.mpr g.2.1)
  obtain ⟨q,r,t⟩ := solve _ (L.proper geo d deg s ord proper) _ entry divide p proper rfl
  obtain ⟨full,agrees⟩ := L.restore geo d deg s ord (Vertex.route_proper proper r) t
  exact ⟨full,p,q,proper,⟨c,entry⟩,r,agrees⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
