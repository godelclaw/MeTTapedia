import MettapediaFourColor.LocalPortFloodChain

/-!
# Colour the exterior with all but one seam tied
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

variable
  [Finite W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R) (d : H.Dart)
  (deg : H.degree d.fst = 5)
  (s : ∀ i : Index 0, H.degree (petal R d (-i)) = 6)

local notation "rim" => decagon.z geo d deg s decagon_order
local notation "hole" => Wheel.core H d.fst
local notation "ray" => fun i : Index 0 => petal R d (-i)

theorem decagon_inside (i : Fin 10) : ∃ t ∈ hole, H.Adj (rim i) t := by
  obtain ⟨_,v,e,f⟩ := decagon.outermost geo d deg s decagon_order i
  exact ⟨v,.inr e,f.symm⟩

theorem even_sparse : Sparse H rim EvenSite := by
  intro i l j r e
  rcases decagon_induced geo d deg s _ _ e with eq|eq
  · exact even_spaced i l (eq.symm ▸ r)
  exact even_spaced j r (eq.symm ▸ l)

theorem chain_colour [Fintype W] (surf : Surface H) (low : ∀ i, H.degree i ≤ 6)
    (x : Fin 10) (even : EvenSite x) :
    ∃ p, Holds H (Support hole rim (Chain x)) (Ports hole) p := by
  classical
  have pair (i) (m : i ∈ hole) : ∃ j ∈ hole, H.Adj i j := by
    rcases m with v|v
    · exact ⟨_,.inr d.adj,v.symm ▸ d.adj⟩
    exact ⟨_,.inl rfl,v.symm⟩
  exact (decagon_band geo d deg s).initial surf.planar surf.connected surf.around
    surf.twice (square geo) (across geo) (fun i _ _ => low i) (connected_core H d.fst)
    (decagon_inside geo d deg s) pair (fun i a j b => even_sparse geo d deg s i a.1 j b.1)
    (launch geo d deg s decagon_order (chain_first even))
    (paths geo d deg s decagon_order (chain_paths x)) (chain_rank even)

end Flood

end
end FourColor.Augment.Local.Port.Height
