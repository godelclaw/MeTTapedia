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

theorem begin_wheel [Fintype W] (surf : Surface H)
    (low : ∀ i, H.degree (L.z geo d deg s ord i) ≤ 6)
    (clear : Supply H (Support (Wheel.core H d.fst) (L.z geo d deg s ord) (· ∈ A))
      (Ports (Wheel.core H d.fst)) (L.z geo d deg s ord))
    (gap : Layout.Spaced A) (early : First L (· ∈ A))
    (pins : ∀ i ∈ A, Twin L i) (sides : Flanks (· ∈ A))
    {P : Fin k → Prop} (active : ∀ i ∈ A, 6 ≤ H.degree (L.z geo d deg s ord i) → P i)
    {h : Fin k → ℕ} (rank : Order P h) :
    ∃ p, Holds H (Support (Wheel.core H d.fst) (L.z geo d deg s ord) (· ∈ A))
      (Ports (Wheel.core H d.fst)) p := by
  classical
  have inside (i) : ∃ t ∈ Wheel.core H d.fst, H.Adj (L.z geo d deg s ord i) t := by
    obtain ⟨_,v,e,f⟩ := L.outermost geo d deg s ord i
    exact ⟨v,.inr e,f.symm⟩
  have pair (i) (m : i ∈ Wheel.core H d.fst) : ∃ j ∈ Wheel.core H d.fst, H.Adj i j := by
    rcases m with v|v
    · exact ⟨_,.inr d.adj,v.symm ▸ d.adj⟩
    exact ⟨_,.inl rfl,v.symm⟩
  let z := L.z geo d deg s ord
  have B := band geo d deg s ord
  have rim (i j) (e : H.Adj (z i) (z j)) : Near i j := by
    rcases L.consecutive geo d deg s ord i j e with r|r
    · exact .inr r.symm
    exact .inl r.symm
  exact B.open_seam surf low clear rim
    (fun i a => twin geo d deg s ord (pins i a)) sides (connected_core H d.fst)
    inside pair (show Sparse H (L.z geo d deg s ord) (· ∈ A) from fun i a j b =>
      (L.spaced_layer geo d deg s ord gap).independent _ ⟨i,a,rfl⟩ _ ⟨j,b,rfl⟩)
    (launch geo d deg s ord early)
    active rank

theorem finish_ties [Fintype W]
    (start : ∃ p, Holds H (Support (Wheel.core H d.fst) (L.z geo d deg s ord) (· ∈ A))
      (Ports (Wheel.core H d.fst)) p)
    (pick : Test L A) (solve : L.Strategy A)
    (divide : Divides (Wheel.puncture H d.fst) (L.z geo d deg s ord)) :
    ∃ full : H.Coloring Color, ∃ p q,
      Vertex.Proper (Wheel.puncture H d.fst) p ∧ (∃ c, Layout.Takes A (p ∘ L.z geo d deg s ord) c) ∧
      Vertex.Route (Wheel.puncture H d.fst) p q ∧
      ∀ v ∉ Wheel.core H d.fst, palette (full v) = q v := by
  classical
  let z := L.z geo d deg s ord
  have B := band geo d deg s ord
  obtain ⟨p,ok⟩ := start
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

theorem open_wheel [Fintype W] (surf : Surface H)
    (low : ∀ i, H.degree (L.z geo d deg s ord i) ≤ 6)
    (clear : Supply H (Support (Wheel.core H d.fst) (L.z geo d deg s ord) (· ∈ A))
      (Ports (Wheel.core H d.fst)) (L.z geo d deg s ord))
    (pick : Test L A) (pins : ∀ i ∈ A, Twin L i) (sides : Flanks (· ∈ A))
    (solve : L.Strategy A) (divide : Divides (Wheel.puncture H d.fst) (L.z geo d deg s ord)) :
    ∃ full : H.Coloring Color, ∃ p q,
      Vertex.Proper (Wheel.puncture H d.fst) p ∧ (∃ c, Layout.Takes A (p ∘ L.z geo d deg s ord) c) ∧
      Vertex.Route (Wheel.puncture H d.fst) p q ∧
      ∀ v ∉ Wheel.core H d.fst, palette (full v) = q v := by
  obtain ⟨h,f⟩ := pick.order
  exact finish_ties geo d deg s ord
    (begin_wheel geo d deg s ord surf low clear pick.gap pick.early pins sides
      (fun _ m _ => m) f) pick solve divide

theorem seam_wheel (surf : Surface H) (low : ∀ i, H.degree i ≤ 6)
    (pick : Test L A) (pins : ∀ i ∈ A, Twin L i) (sides : Flanks (· ∈ A))
    (solve : L.Strategy A) (divide : Divides (Wheel.puncture H d.fst) (L.z geo d deg s ord)) :
    ∃ full : H.Coloring Color, ∃ p q,
      Vertex.Proper (Wheel.puncture H d.fst) p ∧ (∃ c, Layout.Takes A (p ∘ L.z geo d deg s ord) c) ∧
      Vertex.Route (Wheel.puncture H d.fst) p q ∧
      ∀ v ∉ Wheel.core H d.fst, palette (full v) = q v := by
  classical
  let _ := Fintype.ofFinite W
  exact open_wheel geo d deg s ord surf (fun _ => low _)
    (.inl (.inl (clear_low fun _ _ _ => low _))) pick pins sides solve divide

end Flood

end
end FourColor.Augment.Local.Port.Height
