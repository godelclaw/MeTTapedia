import MettapediaFourColor.StraightRidgeRead
import MettapediaFourColor.StraightIsolatedFlow

/-!
# Conservation across mixed low and high edges
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction hiding none
open Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Port.Wheel Parallel Ternary

namespace Ridge
open View

attribute [local instance] Classical.propDecidable
variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

/-- A directed difference cancels in the full rotation. A position
occupied by another high vertex pays and takes nothing. -/
def shift (R : Data G) (d : G.Dart) : ℤ :=
  if code d = 7 then 0 else
    angle (look R d) (farL R d.symm) -
      if (look R d).c = 7 then fee (look R d).next (look R d.symm).prev else 0

def load (R : Data G) (d : G.Dart) : ℤ :=
  rate (look R d) + shift R d - shift R (R.vertexRotation d)

def entry (R : Data G) (d : G.Dart) :=
  if G.degree d.fst ≤ 6 then -load R d else if G.degree d.snd ≤ 6 then load R d.symm else 0

def net (R : Data G) (v : W) : ℤ := ∑ w, along (entry R) v w

include geo
variable (quiet : Quiet G) (safe : PairChecks R)

omit [Fintype W] in
theorem moving (d : G.Dart) (low : G.degree d.snd ≤ 6) :
    shift R (R.vertexRotation d) =
      angle (look R (R.vertexRotation d)) (farL R (R.vertexRotation d).symm) := by
  have b : code d ≠ 7 :=
    fun ht => low.not_gt ((tier_of (geo.minimum_degree d.snd)).2.2.mp ht)
  have no : (look R (R.vertexRotation d)).c ≠ 7 := by
    change code (R.vertexRotation.symm (R.vertexRotation d)) ≠ 7
    simpa using b
  rw [shift,ite_eq_right no,sub_zero]
  split
  · rename_i t
    unfold angle
    exact (ite_eq_left (Or.inl t)).symm
  rfl

omit [Fintype W] in
theorem cross_load [Finite W] (d : G.Dart) (small : G.degree d.fst ≤ 6)
    (low : G.degree d.snd ≤ 6) : load R d = give (look R d) (look R d.symm) := by
  have b : code d ≠ 7 :=
    fun ht => low.not_gt ((tier_of (geo.minimum_degree d.snd)).2.2.mp ht)
  rw [load,moving geo d low,shift,ite_eq_right b,opposite geo,(swivel geo d small).1]
  unfold give
  change _ = _ + angle _ (farL R d.symm) - angle _ (farR R d.symm) - _
  omega

include quiet safe in
omit [Fintype W] in
theorem balanced [Finite W] (d : G.Dart) (small : G.degree d.fst ≤ 6) (low : G.degree d.snd ≤ 6) :
    load R d + load R d.symm ≤ 0 := by
  rw [cross_load geo d small low,cross_load geo d.symm low small,Dart.symm_symm]
  refine low_edge (reading geo quiet safe d small).1
    (reading geo quiet safe d.symm low).1 ⟨?_,size_code geo d small,?_,?_⟩
  · rw [size_code geo d.symm low,Dart.symm_symm]; rfl
  · exact (back geo d).symm
  exact (other geo d).symm

include quiet safe in
omit [Fintype W] in
theorem edge [Finite W] (d : G.Dart) : 0 ≤ entry R d + entry R d.symm := by
  simp only [entry,Dart.symm_symm]
  change 0 ≤ (if G.degree d.fst ≤ 6 then -load R d else if G.degree d.snd ≤ 6 then
      load R d.symm else 0) +
    (if G.degree d.snd ≤ 6 then -load R d.symm else if G.degree d.fst ≤ 6 then load R d else 0)
  split_ifs with a b b
  · have := balanced geo quiet safe d a b
    omega
  all_goals omega

include quiet safe in
theorem nonnegative : 0 ≤ ∑ v, net R v := by
  have pos (v w : W) :
      0 ≤ along (entry R) v w + along (entry R) w v := by
    by_cases a : G.Adj v w
    · simp only [along,dite_eq_left a,dite_eq_left a.symm]
      exact edge geo quiet safe ⟨(v,w),a⟩
    simp [along,a,mt Adj.symm a]
  have t := Finset.sum_nonneg (s := Finset.univ) fun v _ =>
    Finset.sum_nonneg (s := Finset.univ) fun w _ => pos v w
  simp only [Finset.sum_add_distrib] at t
  conv_rhs at t => rhs; rw [Finset.sum_comm]
  unfold net
  omega

theorem paid (d : G.Dart) (num : G.degree d.fst = n + 5)
    (small : G.degree d.fst ≤ 6) :
    net R d.fst = -∑ i : Index n, rate (look R (spoke R d i)) := by
  have h (i : Index n) : entry R (spoke R d i) =
      -(rate (look R (spoke R d i)) + shift R (spoke R d i) -
      shift R (spoke R d (i-1))) := by
    rw [entry,spoke_centre,ite_eq_left small,load,advance geo d num]
  have t : ∑ i : Index n, shift R (spoke R d (i-1)) =
      ∑ i : Index n, shift R (spoke R d i) :=
    Equiv.sum_comp (Equiv.subRight (1 : Index n)) (fun i => shift R (spoke R d i))
  rw [net,scan geo (entry R) d num]
  simp only [h,Finset.sum_neg_distrib,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,t,add_sub_cancel_right]

include quiet safe in
theorem payment (l : G.degree v ≤ 6) : net R v + unpaid G v ≤ 0 := by
  have m := geo.minimum_degree v
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := v)).mp (by omega)
  let d : G.Dart := ⟨(v,x),e⟩
  have h : G.degree d.fst = G.degree d.fst - 5 + 5 := (Nat.sub_add_cancel m).symm
  change net R d.fst + unpaid G d.fst ≤ 0
  have := (reading geo quiet safe d l).2
  rw [paid geo d h l]
  omega

end Ridge

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
