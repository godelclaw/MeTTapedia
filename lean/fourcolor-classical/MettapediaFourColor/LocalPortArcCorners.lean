import MettapediaFourColor.LocalPortArcRead
import MettapediaFourColor.ExceptionalCoreCollision

/-!
# The two new corners of an open wheel

A cut before the first and after the penultimate petal exposes two
edges of the retained petal. Their directions follow from the cyclic
order around those two neighbours, independent of the retained degree.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {n k s : ℕ} [NeZero k]
namespace Arc

variable {O : Layout n (s + 2)} {L : Layout n k} (a : Align O L)
  {V : Type} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : Index n, G.degree (petal R d (-i)) = L.width i + 4)

local notation "z" => L.z geo d degree profile a.order
local notation "H" => petal R d (-(last n))

theorem first_around :
    Corner R (petal R d (-(0 : Index n))) (z 0) H ∧
    Corner R (petal R d (-(0 : Index n))) H d.fst := by
  let i : Index n := 0
  have zero : L.start i = 0 := by rw [a.fits.start,show i.val = 0 from rfl,Row.first,Nat.cast_zero]
  have ret : H = petal R d (-i+1) := by rw [neg_last]; simp [i]
  rw [← zero,ret,L.read_first geo d degree profile a.order]
  constructor
  · let j : Fin (L.width i+4) := ⟨L.width i+3,by omega⟩
    have h := WheelNeighborhood.corner R (Layout.atPetal geo d degree i)
      geo.cyclic (profile i) (by omega) j
    rw [show WheelNeighborhood.next (by omega : 0 < L.width i + 4) j = 0 from
      Fin.ext (Nat.mod_self _)] at h
    simp only [WheelNeighborhood.neighbor,Fin.val_zero,WheelNeighborhood.around,
      pow_zero,Equiv.Perm.one_apply] at h
    exact h
  exact ⟨(EvenWheelBoundaryReading.base R d geo.cyclic degree geo.triangular (-i)).adj,
    (petal_adjacent R d (-i)).symm,first_turn R d geo.cyclic degree geo.triangular (-i)⟩

theorem final_around :
    Corner R (petal R d (-pen n)) H (z (s : Fin k)) ∧
    Corner R (petal R d (-pen n)) d.fst H := by
  have tail : L.start (pen n+1) = (s : Fin k) := by
    rw [pen_step,a.fits.start,show (last n).val = n+4 from rfl,a.cut]
  have ret : H = petal R d (-pen n - 1) := by
    rw [← pen_step,neg_add,sub_eq_add_neg]
  rw [← tail,ret,L.read_end geo d degree profile a.order]
  constructor
  · have h := RotationStarArc.corner R (Layout.atPetal geo d degree (pen n)) 2
    change Corner R _ (Layout.point geo d degree (pen n) 2) _ at h
    rw [Layout.point,around_two] at h
    exact h
  have t := second_turn R d geo.cyclic degree geo.triangular (-pen n)
  exact ⟨(petal_adjacent R d (-pen n)).symm,by
    have e := (WheelNeighborhood.around R (Layout.atPetal geo d degree (pen n)) 2).adj
    rw [WheelNeighborhood.around_fst,Layout.atPetal,around_two] at e
    exact e,t⟩

include geo degree in
theorem end_cases (i : Index n) (edge : G.Adj (petal R d (-i)) H) :
    i = 0 ∨ i = pen n := by
  rcases (petal_edge_iff R d geo.cyclic degree geo.triangular geo.triangle_facial _ _).mp
    edge with h|h
  · left
    rw [neg_last] at h
    exact neg_eq_zero.mp (add_right_cancel (h.symm.trans (zero_add _).symm))
  right
  apply neg_injective
  rw [h,← pen_step,neg_add]
  abel

end Arc
end
end FourColor.Augment.Local.Port.Wheel
