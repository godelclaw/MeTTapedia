import MettapediaFourColor.StraightBranchMixBase

/-!
# How much can the same pentagon owe in both directions?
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

namespace Mix
open Port.Height.Flood

/-- Record five, seven and other in that order. -/
def key (G : SimpleGraph W) [G.LocallyFinite] (p : W) : Fin 3 :=
  if G.degree p = 5 then 0 else if G.degree p = 7 then 1 else 2

def amount (l c r : Fin 3) : ℕ :=
  if c = 0 then 0 else Relief.price (decide (c = 2)) (decide (l = 0)) (decide (r = 0))

def half (l c r : Fin 3) : ℕ :=
  if l = 2 then (if c = 0 then 2 else 0) + (if r = 0 then 1 else 0) else 0

def angle (a b c d e : Fin 3) : ℕ :=
  if c = 1 then half b d a + half d b e else 0

def intake (b : Fin 5 → Fin 3) :=
  ∑ i, amount (b i) (b (i+1)) (b (i+1+1))

def expense (b : Fin 5 → Fin 3) :=
  ∑ i, angle (b (i-1)) (b i) (b (i+1)) (b (i+1+1)) (b (i+1+1+1))

set_option maxHeartbeats 6000000 in
-- A run with two ends can have two active boundary angles, or one
-- angle active on both sides. A middle seven needs special care:
-- it can receive through its neighbours but cannot send to them.
theorem pentagon (b : Fin 5 → Fin 3) (ok : admissible (fun i => decide (b i = 0))) :
    expense b ≤ 4 ∧ 12 + expense b ≤ intake b + 6 := by
  have check : ∀ a b c d e : Fin 3, let s : Fin 5 → Fin 3 := ![a,b,c,d,e]
      admissible (fun i => decide (s i = 0)) →
        expense s ≤ 4 ∧ 12 + expense s ≤ intake s + 6 := by decide +kernel
  have eq : ![b 0, b 1, b 2, b 3, b 4] = b := by funext i; fin_cases i <;> rfl
  have read := check (b 0) (b 1) (b 2) (b 3) (b 4)
  dsimp only at read
  rw [eq] at read
  exact read ok

theorem zero : key G p = 0 ↔ G.degree p = 5 := by
  unfold key
  split_ifs <;> simp_all

theorem one : key G p = 1 ↔ G.degree p = 7 := by
  unfold key
  split_ifs <;> simp_all

theorem two : key G p = 2 ↔ G.degree p ≠ 5 ∧ G.degree p ≠ 7 := by
  unfold key
  split_ifs <;> simp_all

end Mix

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
