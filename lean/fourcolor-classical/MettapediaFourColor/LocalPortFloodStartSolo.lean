import MettapediaFourColor.LocalPortFloodOpenSolo

/-!
# Initial colouring with a lone seven outside the rim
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

theorem start_solo {v : W} [Fintype W] (surf : Surface H)
    (low : ∀ i, H.degree (L.z geo d deg s ord i) ≤ 6)
    (fields : WheelFields H)
    (solo : Solo H (L.z geo d deg s ord) v)
    (clear : ¬Clasp H (L.z geo d deg s ord) (· ∈ A) v)
    (gap : Layout.Spaced A) (early : First L (· ∈ A))
    (pins : ∀ i ∈ A, Twin L i) (sides : Flanks (· ∈ A))
    {h : Fin k → ℕ} (rank : Order (· ∈ A) h) :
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
  obtain ⟨p,hp⟩ := fields d
  exact B.open_solo surf low ⟨p,fun _ _ e l r => hp e (port_iff.mp l) (port_iff.mp r)⟩ rim
    (fun i a => twin geo d deg s ord (pins i a)) sides (connected_core H d.fst)
    inside pair (show Sparse H (L.z geo d deg s ord) (· ∈ A) from fun i a j b =>
      (L.spaced_layer geo d deg s ord gap).independent _ ⟨i,a,rfl⟩ _ ⟨j,b,rfl⟩)
    (launch geo d deg s ord early)
    rank solo clear

end Flood

end
end FourColor.Augment.Local.Port.Height
