import MettapediaFourColor.StraightRebateChecks
import MettapediaFourColor.StraightExcessFlow
import MettapediaFourColor.StraightAngleJoin

/-!
# Balancing both ends of a low edge with the same outer tips
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated.Rebate
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction hiding none
open Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

open View

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

def load (R : Data G) (d : G.Dart) : ℤ :=
  give (look R d) (look R d.symm).r (look R d.symm).l

def entry (R : Data G) (d : G.Dart) :=
  if G.degree d.fst ≤ 6 then -load R d else if G.degree d.snd ≤ 6 then load R d.symm else 0

def net (R : Data G) (v : W) : ℤ := ∑ w, along (entry R) v w

include geo
variable (safe : PairChecks R) (guard : Guards R)

include guard in
theorem coupled (d : G.Dart) (small : G.degree d.fst ≤ 6) (low : G.degree d.snd ≤ 6) :
    joined (look R d) (look R d.symm) := by
  intro a b
  rw [Isolated.size d small (geo.minimum_degree _)] at a
  rw [Isolated.size d.symm low (geo.minimum_degree _)] at b
  exact Angle.linked geo d guard a b

include safe guard in
theorem balanced (d : G.Dart) (small : G.degree d.fst ≤ 6) (low : G.degree d.snd ≤ 6) :
    load R d + load R d.symm ≤ 0 := by
  have b := coupled geo guard d.symm low small
  rw [Dart.symm_symm] at b
  unfold load
  rw [Dart.symm_symm]
  refine low_edge (Excess.reading geo safe d small).1
    (Excess.reading geo safe d.symm low).1 ⟨?_,size_code geo d small,?_,?_⟩
      (coupled geo guard d small low) b
  · rw [size_code geo d.symm low,Dart.symm_symm]; rfl
  · exact (back geo d).symm
  exact (other geo d).symm

include safe guard in
theorem edge (d : G.Dart) : 0 ≤ entry R d + entry R d.symm := by
  simp only [entry,Dart.symm_symm]
  change 0 ≤ (if G.degree d.fst ≤ 6 then -load R d else if G.degree d.snd ≤ 6 then
      load R d.symm else 0) +
    (if G.degree d.snd ≤ 6 then -load R d.symm else if G.degree d.fst ≤ 6 then load R d else 0)
  split_ifs with a b b
  · have := balanced geo safe guard d a b
    omega
  all_goals omega

include safe guard in
theorem nonnegative : 0 ≤ ∑ v, net R v := by
  have pos (v w : W) :
      0 ≤ along (entry R) v w + along (entry R) w v := by
    by_cases a : G.Adj v w
    · simp only [along,dite_eq_left a,dite_eq_left a.symm]
      exact edge geo safe guard ⟨(v,w),a⟩
    simp [along,a,mt Adj.symm a]
  have t := Finset.sum_nonneg (s := Finset.univ) fun v _ =>
    Finset.sum_nonneg (s := Finset.univ) fun w _ => pos v w
  simp only [Finset.sum_add_distrib] at t
  conv_rhs at t => rhs; rw [Finset.sum_comm]
  unfold net
  omega

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated.Rebate
