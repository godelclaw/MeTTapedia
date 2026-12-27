import MettapediaFourColor.LocalPortFloodNative

/-!
# An anchor of degree five opens a closed chain in one pass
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

open PhysicalKempeBoundary

theorem distant_seam (surf : Surface H) (space : ¬CrowdedHigh H) (near : SmallBall H 3 d.fst)
    (pl : Divides (Wheel.puncture H d.fst) rim) (x : Fin 10)
    (even : EvenSite x) (small : H.degree (rim x) ≤ 5) :
    ∃ full : H.Coloring Color, ∃ p q,
      Vertex.Proper (Wheel.puncture H d.fst) p ∧ (∀ i, EvenSite i → p (rim i) = p d.fst) ∧
      Vertex.Route (Wheel.puncture H d.fst) p q ∧
      ∀ v ∉ hole, palette (full v) = q v := by
  classical
  let _ := Fintype.ofFinite W
  have active (i : Fin 10) (m : EvenSite i) (hi : 6 ≤ H.degree (rim i)) : Chain x i :=
    ⟨m,fun eq => Nat.not_lt_of_ge (show H.degree (rim i) ≤ 5 from eq.symm ▸ small) hi⟩
  have sides : Flanks EvenSite := by unfold Flanks EvenSite Near; decide +kernel
  obtain ⟨p,h⟩ := begin_wheel geo d deg s decagon_order surf
    (fun i => (rim_small geo d deg s decagon_order near i).here)
    (clear_rim geo d deg s decagon_order space near _) even_spaced even_first
    even_double sides active (chain_rank even)
  have ok : Vertex.Proper (Wheel.puncture H d.fst) p :=
    fun {_ _} g => h.1 g.2.2 (port_iff.mpr g.1) (port_iff.mpr g.2.1)
  have tied : ∀ i, EvenSite i → p (rim i) = p d.fst :=
    fun i m => h.2 (.inr ⟨i,m,rfl⟩) (.inl (.inl rfl))
  have chain : Reaches decagon.Ready (p ∘ rim) :=
    tied_route (decagon.proper geo d deg s decagon_order ok) tied
  obtain ⟨q,path,u⟩ := chain pl p ok rfl
  obtain ⟨full,a⟩ := decagon.restore geo d deg s decagon_order (Vertex.route_proper ok path) u
  exact ⟨full,p,q,ok,tied,path,a⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
