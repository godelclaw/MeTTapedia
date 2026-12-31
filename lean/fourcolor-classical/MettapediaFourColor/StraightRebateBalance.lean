import MettapediaFourColor.StraightRebateFlow
import MettapediaFourColor.StraightRebateOpposite

/-!
# Summing the rebate twice, once from each end of a shared corner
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

theorem prev_sum (f : Index n → ℤ) :
    ∑ i, f (i-1) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.subRight (1 : Index n)) f

theorem next_sum (f : Index 1 → ℤ) :
    ∑ i, f (i+3) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight (3 : Index 1)) f

include geo

def bonus (R : Data G) (d : G.Dart) (i : Index n) : ℤ :=
  premium (atSite (rowTier R d) i) (farL R (spoke R d i).symm)

theorem rotation (d : G.Dart) (num : G.degree d.fst = n + 5)
    (small : G.degree d.fst ≤ 6) :
    net R d.fst = -(total (n := n) (rowTier R d) + 2 * ∑ i : Index n, bonus R d i) := by
  let val (i : Index n) := atSite (rowTier R d) i
  let fee (i : Index n) := change (val i) (farL R (spoke R d i).symm)
  have h (i : Index n) : entry R (spoke R d i) =
      -(amount (val i) + fee i - fee (i-1) + bonus R d i + bonus R d (i-1)) := by
    have low : G.degree (spoke R d i).fst ≤ 6 := by rwa [spoke_centre]
    have eq := (swivel geo (spoke R d i) low).1
    rw [advance geo d num] at eq
    rw [entry, ite_eq_left low, load, give]
    have l : (look R (spoke R d i).symm).l = farL R (spoke R d i).symm := rfl
    have r : (look R (spoke R d i).symm).r =
        farL R (spoke R d (i-1)).symm := jump geo d num i
    rw [← eq,l,r,observe geo d num,observe geo d num]
    rfl
  have t := prev_sum fee
  have u := prev_sum (bonus R d (n := n))
  rw [net,scan geo (entry R) d num]
  simp only [h,Finset.sum_neg_distrib,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,t,u,add_sub_cancel_right]
  rw [add_assoc,two_mul]
  rfl

omit [Fintype W] in
theorem credit [Finite W] (rule : NoCrown R) (d : G.Dart) (num : G.degree d.fst = 6) :
    0 ≤ 2 * ∑ i : Index 1, bonus R d i := by
  have sum : 0 ≤ ∑ i : Index 1, (bonus R d i + bonus R d (i+3)) := by
    apply Finset.sum_nonneg
    intro i _
    unfold bonus
    exact opposed geo rule d num i
  have eq := next_sum (bonus R d)
  rw [Finset.sum_add_distrib] at sum
  rw [eq] at sum
  rw [two_mul]
  exact sum

theorem payment (safe : PairChecks R) (rule : NoCrown R) (small : G.degree v ≤ 6) :
    net R v + (if G.degree v = 5 then 3840 else 0) ≤ 0 := by
  have m := geo.minimum_degree v
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := v)).mp (by omega)
  let d : G.Dart := ⟨(v,x),e⟩
  change net R d.fst + (if G.degree d.fst = 5 then 3840 else 0) ≤ 0
  change G.degree d.fst ≤ 6 at small
  change 5 ≤ G.degree d.fst at m
  rcases (by omega : G.degree d.fst = 5 ∨ G.degree d.fst = 6) with a|a
  · let f (i : Index 0) := station G (places R d i)
    have t := pentagon (band (f 0)) (band (f 1)) (band (f 2))
      (band (f 3)) (band (f 4))
    have eq : ![tier (f 0),tier (f 1),tier (f 2),tier (f 3),tier (f 4)] =
        rowTier (n := 0) R d := by funext i; fin_cases i <;> rfl
    simp only [read_band,eq] at t
    have b := t
      ⟨PairChecks.small_rules geo safe d a small,
        PairChecks.across geo safe d a⟩
    have z (i : Index 0) : bonus R d i = 0 :=
      five_digit (fun j => isTag (spoke R d j)) i _
    rw [rotation geo d (n := 0) a small,ite_eq_left a]
    simp only [z,Finset.sum_const_zero]
    omega
  let f (i : Index 1) := station G (places R d i)
  have t := hexagon (band (f 0)) (band (f 1)) (band (f 2))
    (band (f 3)) (band (f 4)) (band (f 5))
  have eq : ![tier (f 0),tier (f 1),tier (f 2),tier (f 3),tier (f 4),tier (f 5)] =
      rowTier (n := 1) R d := by funext i; fin_cases i <;> rfl
  simp only [read_band,eq] at t
  have b := t
    ⟨PairChecks.small_rules geo safe d a small,
      PairChecks.no_bends geo safe d a,PairChecks.opposed geo safe d a⟩
  rw [rotation geo d (n := 1) a small]
  have := credit geo rule d a
  split <;> omega

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated.Rebate
