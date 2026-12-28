import MettapediaFourColor.StraightPoleSplitFloor
import MettapediaFourColor.StraightPoleThirtySeven

/-!
# The cost of high neighbours in a failed repair
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c d u : W}

open Port.Wheel
variable {n : ℕ}

def largeDegree (G : SimpleGraph W) [G.LocallyFinite] (v : W) :=
  ((G.neighborFinset v).filter fun z => 7 ≤ G.degree z).card

include geo in
theorem large_read (d : G.Dart) (deg : G.degree d.fst = n + 5) :
    largeDegree G d.fst = peaks (n := n) (fun i => G.degree (petal R d (-i))) := by
  let f (z : W) := elevated (G.degree z)
  have read : largeDegree G d.fst = ∑ z ∈ G.neighborFinset d.fst, f z := by
    unfold f elevated largeDegree
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  rw [read,sum_petals (R := R) d deg geo.cyclic f]
  exact (Equiv.sum_comp (Equiv.neg _) (fun i : Index n => f (petal R d i))).symm

theorem quota_long (f : Index n → ℕ) (lo : ∀ i, 5 ≤ f i) (first : 7 ≤ f 0)
    (wide : 8 ≤ n+5) (many : 2 ≤ peaks f) : quota (peaks f) ≤ floorSum f := by
  have b := credit_rim f lo
  by_cases room : peaks f + 2 ≤ n + 5
  · have := two_ends f first room
    unfold quota
    split_ifs <;> omega
  unfold quota
  split_ifs <;> omega

set_option maxHeartbeats 600000 in
include geo in
theorem save_quota (cov : Covered G) (guard : Protected G) (closed : NoOpen R)
    (shut : ¬ HasWindow R) (high : 7 ≤ G.degree v) (bad : ¬Touch G v → ¬FitsRim R v) :
    quota (largeDegree G v) ≤ saved G v := by
  by_cases few : largeDegree G v ≤ 1
  · rw [quota,ite_eq_left few]
    exact save_thirty_seven geo cov guard closed high bad
  have pos : 0 < largeDegree G v := by omega
  unfold largeDegree at pos
  obtain ⟨x,h⟩ := Finset.card_pos.mp pos
  obtain ⟨m,large⟩ := Finset.mem_filter.mp h
  let d : G.Dart := ⟨(v,x),(G.mem_neighborFinset _ _).mp m⟩
  let n := G.degree v - 5
  have deg : G.degree d.fst = n + 5 := (Nat.sub_add_cancel (show 5 ≤ G.degree v by omega)).symm
  have read {j : ℕ} (size : G.degree d.fst = j+5) :
      2 ≤ peaks (n := j) (fun i => G.degree (petal R d (-i))) := by
    rw [← large_read geo d size]
    exact Nat.lt_of_not_ge few
  have first {j : ℕ} : 7 ≤ G.degree (petal R d (-(0 : Index j))) := by
    rw [neg_zero]
    exact large
  by_cases wide : 8 ≤ G.degree v
  · change quota (largeDegree G d.fst) ≤ saved G d.fst
    rw [large_read geo d deg]
    apply le_trans _ (floor_rim geo cov guard d deg high).1
    exact quota_long (n := n) (fun i => G.degree (petal R d (-i)))
      (fun i => geo.minimum_degree _) first (by unfold n; omega) (read deg)
  have seven : G.degree d.fst = 2+5 := show G.degree v = 7 by omega
  change quota (largeDegree G d.fst) ≤ saved G d.fst
  rw [large_read geo d seven]
  apply le_trans _ (floor_rim geo cov guard d seven high).1
  apply le_of_not_gt
  intro low
  rcases split_floor (fun i => G.degree (petal R d (-i)))
      (fun i => geo.minimum_degree _) first (read seven) low with hit|hit
  · exact shut (split_window geo d seven 0 hit)
  exact shut (split_window geo d seven 1 hit)

end
end FourColor.Augment.Local.Straight.Surround
