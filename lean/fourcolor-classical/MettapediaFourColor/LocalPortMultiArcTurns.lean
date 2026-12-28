import MettapediaFourColor.LocalPortMultiArcRead

/-!
# The turn into and out of each petal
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
variable {n k s : ℕ} [NeZero k] [NeZero s]
namespace MultiArc

variable {keep : Index n → Bool} {O : Layout n s} {L : Layout n k}
  (a : Align keep O L)
  {V : Type} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : Index n, G.degree (petal R d (-i)) = L.width i + 4)

local notation "z" => L.z geo d degree profile a.full
local notation "P" => (fun i : Index n => petal R d (-i))
local notation "b" => boundary a geo d degree profile

theorem left_turn (i : Index n) :
    Corner R (P i) (z (L.start i)) (P (i - 1)) ∧ Corner R (P i) (P (i - 1)) d.fst := by
  have eq : P (i-1) = petal R d (-i+1) := by
    change petal R d (-(i-1)) = _
    rw [show -(i-1) = -i+1 by abel]
  rw [eq,L.read_first geo d degree profile a.full]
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

theorem right_turn (i : Index n) :
    Corner R (P i) (P (i+1)) (z (L.start (i+1))) ∧ Corner R (P i) d.fst (P (i+1)) := by
  have eq : P (i+1) = petal R d (-i-1) := by
    change petal R d (-(i+1)) = _
    rw [show -(i+1) = -i-1 by abel]
  rw [eq,L.read_end geo d degree profile a.full]
  constructor
  · have h := RotationStarArc.corner R (Layout.atPetal geo d degree i) 2
    change Corner R _ (Layout.point geo d degree i 2) _ at h
    rw [Layout.point,around_two] at h
    exact h
  have t := second_turn R d geo.cyclic degree geo.triangular (-i)
  exact ⟨(petal_adjacent R d (-i)).symm,by
    have e := (WheelNeighborhood.around R (Layout.atPetal geo d degree i) 2).adj
    rw [WheelNeighborhood.around_fst,Layout.atPetal,around_two] at e
    exact e,t⟩

theorem step_turn (i : Index n) (r : ℕ) (lt : r < L.width i) :
    Corner R (P i) (z (L.slot i r + 1)) (z (L.slot i r)) := by
  rw [← Layout.step,L.read geo d degree profile a.full _ _ lt,
    L.read geo d degree profile a.full _ _ lt.le]
  have w := RotationStarArc.corner R (Layout.atPetal geo d degree i) (L.width i + 2 - r)
  rw [show L.width i + 3 - (r+1) = L.width i + 2 - r by omega,
    show L.width i + 3 - r = (L.width i + 2 - r) + 1 by omega]
  exact w

include geo degree in
theorem hub_turn (i : Index n) : Corner R d.fst (P (i+1)) (P i) := by
  have h := hub_corner R d geo.cyclic degree (-(i+1))
  rw [show -(i+1)+1 = -i by abel] at h
  exact h

end MultiArc
end
end FourColor.Augment.Local.Port.Wheel
