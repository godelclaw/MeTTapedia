import MettapediaFourColor.LocalPortFloodWheelFields

/-!
# A wheel can start from a sparse exterior or a supplied opening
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

theorem rim_small (small : SmallBall H 3 d.fst) (i) : SmallBall H 1 (ring i) := by
  obtain ⟨_,v,e,f⟩ := L.outermost geo d deg s ord i
  exact small.edge (.inr e) f

theorem clear_rim [Fintype W] (space : Startable H) (small : SmallBall H 3 d.fst)
    (marks : Fin k → Prop) :
    Supply H (Support hole ring marks) (Ports hole) ring := by
  rcases space with space|field
  case inr =>
    obtain ⟨p,h⟩ := field d
    exact .inr ⟨⟨p,fun _ _ e u v => h e (port_iff.mp u) (port_iff.mp v)⟩,
      fun i _ e => ((rim_small geo d deg s ord small i).step e).here⟩
  refine .inl (.inr ⟨sides geo,square geo,broad_wheel (twice geo) d,?_⟩)
  rintro ⟨X,fort⟩
  apply space
  apply fort.crowded
  · intro a pin
    obtain ⟨i,_,rfl⟩ := unpin pin
    obtain ⟨_,v,e,f⟩ := L.outermost geo d deg s ord i
    exact ⟨v,mt port_iff.mp (not_not.mpr (Or.inr e)),f.symm⟩
  rintro a _ ⟨x,n,f⟩ b g
  have t : x ∈ hole := not_not.mp (mt port_iff.mpr n)
  exact (small.edge t f.symm).step g.symm

theorem distant_wheel (surf : Surface H) (space : Startable H) (small : SmallBall H 3 d.fst)
    (pick : Test L A) (pins : ∀ i ∈ A, Twin L i) (sides : Flanks (· ∈ A))
    (solve : L.Strategy A) (divide : Divides (Wheel.puncture H d.fst) ring) :
    ∃ full : H.Coloring Color, ∃ p q,
      Vertex.Proper (Wheel.puncture H d.fst) p ∧ (∃ c, Layout.Takes A (p ∘ ring) c) ∧
      Vertex.Route (Wheel.puncture H d.fst) p q ∧
      ∀ v ∉ hole, palette (full v) = q v := by
  let _ := Fintype.ofFinite W
  exact open_wheel geo d deg s ord surf (fun i => (rim_small geo d deg s ord small i).here)
    (clear_rim geo d deg s ord space small _) pick pins sides solve divide

end Flood

end
end FourColor.Augment.Local.Port.Height
