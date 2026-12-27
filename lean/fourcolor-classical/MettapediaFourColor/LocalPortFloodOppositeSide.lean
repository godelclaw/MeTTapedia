import MettapediaFourColor.LocalPortFloodThirdProfile

/-!
# Choose a side of the hexagon by the actual rotation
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
  (geo : WheelGeometricDomain.Data R)

include geo in
theorem opposite_side {s v p : W} (size : H.degree s = 6)
    (one : H.Adj s p) (two : H.Adj s v) (off : v ∉ Wheel.core H p)
    (only : ∀ t, H.Adj p t → H.Adj v t → t = s) :
    ∃ x y, Corner R x s p ∧ Corner R x y s ∧ v ∉ Wheel.core H x ∧ H.Adj y v := by
  let d : H.Dart := ⟨(s,p),one⟩
  let z (i : Index 1) := petal R d i
  have edge (i j) : H.Adj (z i) (z j) ↔ Near i j :=
    (petal_edge_iff R d geo.cyclic (n := 1) size geo.triangular
      geo.triangle_facial i j).trans (or_congr eq_comm eq_comm)
  obtain ⟨j,h⟩ : ∃ j, z j = v := WheelNeighborhood.covers R d geo.cyclic (n := 6) size two
  have apart : ¬Near 0 j := fun t => off (.inr (h ▸ ((edge 0 j).mpr t)))
  have diff : j ≠ 0 := by
    rintro rfl
    exact off (.inl h.symm)
  have both (i : Index 1) (m : Near 0 i) (r : Near j i) : False :=
    (petal_adjacent R d i).ne (only (z i) ((edge 0 i).mpr m) (h ▸ ((edge j i).mpr r))).symm
  have pos : j = 3 := by
    fin_cases j
    · exact (diff rfl).elim
    · exact (apart (by unfold Near; decide)).elim
    · exact (both 1 (by unfold Near; decide) (by unfold Near; decide)).elim
    · rfl
    · exact (both 5 (by unfold Near; decide) (by unfold Near; decide)).elim
    exact (apart (by unfold Near; decide)).elim
  subst j
  have c := hub_corner R d geo.cyclic (n := 1) size 0
  have f := hub_corner R d geo.cyclic (n := 1) size 1
  refine ⟨z 1,z 2,Corner.rotate R geo.triangular (Corner.rotate R geo.triangular c),
    Corner.rotate R geo.triangular f,?_,h ▸ (edge 2 3).mpr (by unfold Near; decide)⟩
  rintro (eq|e)
  · exact (show (3 : Index 1) ≠ 1 by decide)
      (petal_injective R d geo.cyclic (n := 1) size (h.trans eq))
  exact (show ¬Near (1 : Index 1) 3 by unfold Near; decide) ((edge 1 3).mp (by rwa [h]))

end Flood

end
end FourColor.Augment.Local.Port.Height
