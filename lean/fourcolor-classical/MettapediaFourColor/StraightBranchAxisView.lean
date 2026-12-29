import MettapediaFourColor.StraightBranchAxisPosition

/-!
# Reading the budget from five consecutive sites
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge.Branch
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

namespace Axis
open Port.Height.Flood

def slot (G : SimpleGraph W) [G.LocallyFinite] (n : ℕ) (a x p y b : W) : ℤ :=
  if G.degree p = 5 then
    if G.degree x = 5 then (if G.degree y = 5 then 2 else 1)
    else if G.degree y = 5 then 1 else feeAt G p
  else if G.degree x = 5 ∧ G.degree y = 5 then
    flux n (G.degree p) (stage G a x p) (stage G b y p)
  else 0

variable [Finite W]
include geo

theorem row_total {n : ℕ} [NeZero n] {r : Fin n → W} (dh : G.degree h = n)
    (lo : 6 ≤ n) (row : RimAt R h r)
    (a : ∀ i : Fin n, i-1 ≠ i+1) (b : ∀ i : Fin n, i-1-1 ≠ i)
    (c : ∀ i : Fin n, i+1+1 ≠ i) :
    weight G h = ∑ i, slot G n (r (i-1-1)) (r (i-1)) (r i) (r (i+1)) (r (i+1+1)) := by
  rw [weight, Relief.around row]
  apply Finset.sum_congr rfl
  intro i _
  have prev := row.edge geo.triangular (i-1)
  have past := row.edge geo.triangular (i-1-1)
  rw [sub_add_cancel] at prev past
  have off : G.degree h ≠ 5 := by omega
  unfold slot
  split
  · rename_i d
    rw [plain geo d (row.spoke _).symm prev.symm (row.spoke _)
      (row.edge geo.triangular i) (row.spoke _) (row.dist.ne (a i)) off]
    by_cases u : G.degree (r (i-1)) = 5 <;> by_cases v : G.degree (r (i+1)) = 5 <;>
      by_cases w : Triangle G (r i) <;> simp [u, v, w, price, feeAt]
  rename_i d
  split
  · rename_i hxy
    rw [display_gap geo off d hxy.1 hxy.2 (row.spoke _) (row.spoke _) prev.symm
      (row.spoke _) (row.edge geo.triangular i) (row.dist.ne (a i))
      (row.spoke _) past.symm (row.dist.ne (b i))
      (row.spoke _) (row.edge geo.triangular _) (row.dist.ne (c i)), dh]
  rename_i off'
  exact vacant geo d (row.spoke _) (row.spoke _) prev.symm (row.spoke _)
    (row.edge geo.triangular i) (row.dist.ne (a i)) (not_and_or.mp off')

theorem view7 {r : Fin 7 → W} (dh : G.degree h = 7) (row : RimAt R h r) :
    weight G h =
      slot G 7 (r 5) (r 6) (r 0) (r 1) (r 2) +
      slot G 7 (r 6) (r 0) (r 1) (r 2) (r 3) +
      slot G 7 (r 0) (r 1) (r 2) (r 3) (r 4) +
      slot G 7 (r 1) (r 2) (r 3) (r 4) (r 5) +
      slot G 7 (r 2) (r 3) (r 4) (r 5) (r 6) +
      slot G 7 (r 3) (r 4) (r 5) (r 6) (r 0) +
      slot G 7 (r 4) (r 5) (r 6) (r 0) (r 1) := by
  rw [row_total geo dh (by decide : 6 ≤ 7) row (by decide) (by decide) (by decide), sum7]
  rfl

theorem view8 {r : Fin 8 → W} (dh : G.degree h = 8) (row : RimAt R h r) :
    weight G h =
      slot G 8 (r 6) (r 7) (r 0) (r 1) (r 2) +
      slot G 8 (r 7) (r 0) (r 1) (r 2) (r 3) +
      slot G 8 (r 0) (r 1) (r 2) (r 3) (r 4) +
      slot G 8 (r 1) (r 2) (r 3) (r 4) (r 5) +
      slot G 8 (r 2) (r 3) (r 4) (r 5) (r 6) +
      slot G 8 (r 3) (r 4) (r 5) (r 6) (r 7) +
      slot G 8 (r 4) (r 5) (r 6) (r 7) (r 0) +
      slot G 8 (r 5) (r 6) (r 7) (r 0) (r 1) := by
  rw [row_total geo dh (by decide : 6 ≤ 8) row (by decide) (by decide) (by decide), Wide.sum8]
  rfl

theorem view9 {r : Fin 9 → W} (dh : G.degree h = 9) (row : RimAt R h r) :
    weight G h =
      slot G 9 (r 7) (r 8) (r 0) (r 1) (r 2) +
      slot G 9 (r 8) (r 0) (r 1) (r 2) (r 3) +
      slot G 9 (r 0) (r 1) (r 2) (r 3) (r 4) +
      slot G 9 (r 1) (r 2) (r 3) (r 4) (r 5) +
      slot G 9 (r 2) (r 3) (r 4) (r 5) (r 6) +
      slot G 9 (r 3) (r 4) (r 5) (r 6) (r 7) +
      slot G 9 (r 4) (r 5) (r 6) (r 7) (r 8) +
      slot G 9 (r 5) (r 6) (r 7) (r 8) (r 0) +
      slot G 9 (r 6) (r 7) (r 8) (r 0) (r 1) := by
  rw [row_total geo dh (by decide : 6 ≤ 9) row (by decide) (by decide) (by decide), Wide.sum9]
  rfl

end Axis

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
