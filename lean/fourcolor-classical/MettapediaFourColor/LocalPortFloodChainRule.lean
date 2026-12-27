import MettapediaFourColor.LocalPortFloodSeamStart
import MettapediaFourColor.LocalPortRibbonRule

/-!
# An open chain of seams supplies the required exterior without a shortcut hypothesis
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

theorem seam_wheel (surf : Surface H) (low : ∀ i, H.degree i ≤ 6)
    (pick : Test L A) (pins : ∀ i ∈ A, Twin L i) (sides : Flanks (· ∈ A))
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
  let z := L.z geo d deg s ord
  have B := band geo d deg s ord
  have rim (i j) (e : H.Adj (z i) (z j)) : Near i j := by
    rcases L.consecutive geo d deg s ord i j e with r|r
    · exact .inr r.symm
    exact .inl r.symm
  obtain ⟨p,ok⟩ := B.seam_start surf low rim
    (fun i a => twin geo d deg s ord (pins i a)) sides (connected_core H d.fst)
    inside pair (show Sparse H (L.z geo d deg s ord) (· ∈ A) from fun i a j b =>
      (L.spaced_layer geo d deg s ord pick.gap).independent _ ⟨i,a,rfl⟩ _ ⟨j,b,rfl⟩)
    (launch geo d deg s ord pick.early)
    f
  let c := p d.fst
  have name {j} (t : j ∈ A) : p (z j) = c := ok.2 (B.pinned.mpr t) (.inl (.inl rfl))
  have entry : Layout.Takes A (p ∘ z) c := by
    refine fun i => ⟨?_,name⟩
    intro eq
    by_contra no
    obtain ⟨j,t,r⟩ := pick.touch i no
    exact ok.1 (B.edge r) (port_iff.mpr (B.outer _)) (port_iff.mpr (B.outer _))
      (eq.trans (name t).symm)
  have proper : Vertex.Proper (Wheel.puncture H d.fst) p :=
    fun {_ _} g => ok.1 g.2.2 (port_iff.mpr g.1) (port_iff.mpr g.2.1)
  obtain ⟨q,r,t⟩ := solve _ (L.proper geo d deg s ord proper) _ entry divide p proper rfl
  obtain ⟨full,agrees⟩ := L.restore geo d deg s ord (Vertex.route_proper proper r) t
  exact ⟨full,p,q,proper,⟨c,entry⟩,r,agrees⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
