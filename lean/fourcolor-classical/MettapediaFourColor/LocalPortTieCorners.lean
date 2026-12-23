import MettapediaFourColor.LocalPortTiePatch

/-!
# Reading the exposed corners in the rotation system

At a removed petal, positive rotation sees the next petal,
hub, previous petal, incoming seam, outgoing seam. A corner
with two surviving ends is one of just three kinds.
-/
namespace FourColor.Augment.Local.Port.Wheel.Fan.Tie
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {n : ℕ} {V : Type} {G : SimpleGraph V} {x : V} {P Y : Index n → V}
variable {R : Data G}

structure Ordered (R : Data G) (x : V) (P Y : Index n → V) : Prop where
  row : Row G x P Y
  hub : ∀ i, Corner R x (P i) (P (i + 1))
  back : ∀ i : Index n, i.val < n + 2 → Corner R (P i) (P (i + 1)) x
  arrive : ∀ i : Index n, i.val < n + 2 → Corner R (P i) (P (i - 1)) (Y i)
  pass : ∀ i : Index n, i.val < n + 2 → Corner R (P i) (Y i) (Y (i + 1))
  leave : ∀ i : Index n, i.val < n + 2 → Corner R (P i) (Y (i + 1)) (P (i + 1))

theorem ordered [Finite V] [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
    (d : G.Dart) (deg : G.degree d.fst = n + 5)
    (five : ∀ i : Index n, i.val < n + 2 → G.degree (petal R d i) = 5) :
    Ordered R d.fst (petal R d) (before geo d deg) := by
  let edge := EvenWheelBoundaryReading.base R d geo.cyclic deg geo.triangular
  let r (i) (t : ℕ) := (WheelNeighborhood.around R (edge i) t).snd
  have zero (i) : r i 0 = petal R d (i + 1) := by
    simp only [r,WheelNeighborhood.around,pow_zero,Equiv.Perm.one_apply]
    rfl
  have three (i) : r i 3 = before geo d deg i := by
    simp only [before,GeometricWheelIndependentHats.seam,WheelHatReading.hat,
      WheelHatReading.port,boundary,sub_add_cancel]
    rfl
  have four (i : Index n) (l : i.val < n + 2) : r i 4 = before geo d deg (i + 1) := by
    have e := last_seam R d geo.cyclic deg geo.triangular i
    rw [five i (by omega)] at e
    rw [before,add_sub_cancel_right]
    exact e
  have corner (i : Index n) (l : i.val < n + 2) (t : Fin 5) :
      Corner R (petal R d i) (r i t.val) (r i (t + 1).val) := by
    have deg' : G.degree (edge i).fst = 5 := five i (by omega)
    have h := WheelNeighborhood.corner R (edge i) geo.cyclic deg' (by decide) t
    rw [show WheelNeighborhood.next (by decide : 0 < 5) t = t + 1 from
      (by fin_cases t <;> rfl)] at h
    exact h
  refine ⟨fromDegrees geo d deg five,hub_corner R d geo.cyclic deg,
    fun i _ => Corner.rotate _ geo.triangular (hub_corner R d geo.cyclic deg i),?_,?_,?_⟩
  · intro i l
    have a : Corner R (petal R d i) (r i 2) (r i 3) := corner i l 2
    rw [three] at a
    rw [show r i 2 = petal R d (i - 1) from around_two R d geo.cyclic deg geo.triangular i] at a
    exact a
  · intro i l
    rw [← three,← four _ l]
    exact corner i l 3
  intro i l
  rw [← four _ l,← zero i]
  exact corner i l 4

namespace Ordered
variable (b : Ordered R x P Y)
include b

omit b in
theorem seamEdge (i : Index n) (l : i.val < n + 2) :
    ring P Y (slot n i.val) = Y i ∧ ring P Y (slot n i.val + 1) = Y (i + 1) := by
  rw [step,early _ _ _ l.le,early _ _ _ (by omega),Nat.cast_add,Nat.cast_one,Fin.cast_val_eq_self]
  exact ⟨rfl,rfl⟩

theorem lastCorner :
    Corner R (P 0) (P (root n)) (Y 0) := by
  have eq : (0 : Index n) - 1 = root n := sub_eq_iff_eq_add.mpr (wrap n).symm
  simpa only [eq] using b.arrive 0 (by simp)

theorem endCorner :
    ∃ i : Index n, i.val < n + 2 ∧ i + 1 = hinge n ∧
      Corner R (P i) (Y (hinge n)) (P (hinge n)) := by
  let i : Index n := ⟨n + 1,by omega⟩
  have lt : i.val < n + 2 := by simp [i]
  have eq : i + 1 = hinge n := Fin.ext (advance i (by simp [i]))
  exact ⟨i,lt,eq,eq ▸ b.leave i lt⟩

end Ordered
end
end FourColor.Augment.Local.Port.Wheel.Fan.Tie
