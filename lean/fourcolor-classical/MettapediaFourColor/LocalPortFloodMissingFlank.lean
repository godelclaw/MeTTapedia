import MettapediaFourColor.LocalPortFloodCommonDart

/-!
# The outer flanks miss the exceptional vertex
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
open FourColor.Augment.Local.Port.Wheel
open EvenWheelBoundaryReading Fin.NatCast
open Crown (ink)
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


variable [Finite W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R) (d : H.Dart)

local notation "z" => (fun i : Index 1 => petal R d (-i))

include geo in
theorem missing_flank {v : W} (size : H.degree d.fst = 6)
    (far : v ∉ Wheel.core H d.fst) (a : H.Adj (z 0) v) (b : H.Adj (z 5) v)
    {i : Index 1} (other : i ≠ 0) (next : i ≠ 5) : v ∉ Wheel.core H (z i) := by
  have edge (j) : H.Adj d.fst (z j) := petal_adjacent R d _
  have inj : Function.Injective z := fun _ _ h => neg_injective
    (petal_injective R d geo.cyclic (n := 1) size h)
  rintro (eq|e)
  · exact far (.inr (eq.symm ▸ edge i))
  have force (j) (ne : i ≠ j) (near : H.Adj (z j) v) : Near i j := by
    have link := (square geo (edge i) e near.symm (edge j).symm
      (fun h => far (.inl h.symm)) (fun h => ne (inj h))).resolve_left
      (fun h => far (.inr h))
    have pos := (petal_edge_iff R d geo.cyclic (n := 1) size geo.triangular
      geo.triangle_facial (-i) (-j)).mp link
    exact (show ∀ x y : Index 1, -y = -x+1 ∨ -x = -y+1 → Near x y by
      unfold Near
      decide) i j pos
  exact (show ∀ j : Index 1, Near j 0 → Near j 5 → False by unfold Near; decide)
    i (force 0 other a) (force 5 next b)

include geo in
theorem shared_end {k : ℕ} [NeZero k] {L : Layout 1 k} {v : W}
    (size : H.degree d.fst = 6)
    (far : v ∉ Wheel.core H d.fst) (a : H.Adj (z 0) v) (b : H.Adj (z 5) v)
    (ord : L.Ordered) (s : ∀ i, H.degree (z i) = L.width i + 4)
    (common : CommonEnd L) : L.z geo d size s ord 0 = v := by
  obtain ⟨r,l⟩ := L.seen geo d size s ord 0 a far
  obtain ⟨t,h⟩ := L.seen geo d size s ord 5 b far
  have eq := L.separate geo d size s ord (l.trans h.symm)
  have atZero := common _ ⟨r,rfl⟩ ⟨t,eq.symm⟩
  rwa [atZero] at l

end Flood

end
end FourColor.Augment.Local.Port.Height
