import MettapediaFourColor.LocalPortFloodFour

/-!
# The fifth anchor is supplied by a pentagonal seam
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

variable [Fintype W]

theorem tie_fifth (surf : Surface H) (low : ∀ i, H.degree i ≤ 6)
    (x : Fin 10) (even : EvenSite x) (small : H.degree (rim x) ≤ 5) :
    ∃ p, Holds H (Support hole rim EvenSite) (Ports hole) p := by
  let S := Support hole rim EvenSite
  let Y := Ports hole
  have B := decagon_band geo d deg s
  obtain ⟨p,h⟩ := chain_colour geo d deg s surf low x even
  have link := extend_link (connected_core H d.fst) (decagon_inside geo d deg s) EvenSite
  have keep : ∀ i ∈ S, i ≠ rim x → i ∈ Support hole rim (Chain x) := by
    rintro i (m|⟨j,f,rfl⟩) n
    · exact .inl m
    exact .inr ⟨j,⟨f,fun q => n (congrArg rim q)⟩,rfl⟩
  apply add_anchor surf.planar link (even_sparse geo d deg s).apart h keep (B.pinned.mpr even)
  intro U sub hard
  have single : Single H S U := single_loss (fun i _ _ => low i) sub hard
  have gone : ∀ i ∈ hole, i ∉ U := fun _ m e => port_iff.mp (sub e) m
  have quiet := B.launch (launch geo d deg s decagon_order even_first)
    (fun i _ _ => low i) U sub hard
  have dead (j : Fin 10) (f : ¬EvenSite j) : rim j ∉ U := by
    obtain ⟨t,m,e⟩ := decagon_inside geo d deg s j
    exact fun h => quiet t (mt port_iff.mp (not_not.mpr m)) ⟨_,e.symm,h,mt B.pinned.mp f⟩
  have pair : ∀ i : Fin 10, EvenSite i → ∃ j k, j ≠ k ∧ Near i j ∧ Near i k ∧
      ¬EvenSite j ∧ ¬EvenSite k := by unfold EvenSite Near; decide +kernel
  obtain ⟨j,k,n,v,w,l,r⟩ := pair x even
  exact four_losses surf.twice single small (twin geo d deg s decagon_order (even_double x even))
    gone (B.inj.ne n) (B.edge v) (B.edge w) (B.outer _) (B.outer _) (dead j l) (dead k r)

end Flood

end
end FourColor.Augment.Local.Port.Height
