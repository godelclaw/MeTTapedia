import MettapediaFourColor.StraightPoleFee

/-!
# The sharp costs from the one-gap exclusion
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

open Port.Height.Flood

def due (G : SimpleGraph W) [G.LocallyFinite] (v : W) :=
  min (fee (G.degree v)) ((rim_fives G v).card + 6 - G.degree v)

def shortCost (G : SimpleGraph W) [Fintype W] [G.LocallyFinite] :=
  ∑ v ∈ narrowFaces G, due G v

theorem FanDistance.of_single {v : W} (nf : ¬Fork G v) (r : ℕ) : FanDistance G v r :=
  fun a b u t _ => Classical.byContradiction fun ne => nf ⟨a,b,u,t,ne⟩

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v : W}
    (cov : Covered G) (sparse : Sparse G)

theorem shortCost_le : shortCost G ≤ narrowCost G := by
  apply Finset.sum_le_sum
  intro v _
  unfold due fee capacity
  split_ifs <;> omega

theorem shortCost_small
    (few : ((narrowFaces G).filter fun x => G.degree x ≤ 9).card ≤ 5) : shortCost G < 12 := by
  have t := Finset.sum_le_sum (s := narrowFaces G) fun x _ =>
    show due G x ≤ (if G.degree x ≤ 9 then 2 else 0) by
      unfold due fee
      split_ifs <;> omega
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul] at t
  unfold shortCost
  omega

theorem six_due (h : 12 ≤ shortCost G) :
    6 ≤ ((narrowFaces G).filter fun v => 0 < due G v).card := by
  have t := Finset.sum_le_sum (s := narrowFaces G) fun x _ =>
    show due G x ≤ (if 0 < due G x then 2 else 0) by
      unfold due fee
      split_ifs <;> omega
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul] at t
  unfold shortCost at h
  omega

include geo cov sparse
open Classical in
theorem fee_charge (h : 7 ≤ G.degree v) (s : Separated G 4) (bad : ¬Seven G v) :
    (∑ p ∈ rim_fives G v, share G p) + 12 ≤
      2 * G.degree v + 2 * (if ¬FanDistance G v 5 then due G v else 0) := by
  by_cases w : FanDistance G v 5
  · simpa [w] using narrow_charge geo cov sparse h s bad
  have f : Fork G v := Classical.byContradiction fun nf => w (FanDistance.of_single nf 5)
  have lim := price_and_profile geo cov (s _ h) f (apart_no_fan geo cov sparse h (s.free v h)) h bad
  have bound := lim.1
  have l := Finset.sum_le_sum (s := rim_fives G v) fun p _ =>
    show share G p ≤ 2 by unfold share; split <;> omega
  rw [Finset.sum_const,smul_eq_mul] at l
  simp only [w,not_false_eq_true,ite_true,due]
  omega

theorem due_profile (s : Separated G 4) (m : v ∈ narrowFaces G)
    (bad : ¬Seven G v) (pos : 0 < due G v) : HotRim R v := by
  obtain ⟨h,w⟩ := mem_narrow.mp m
  have f : Fork G v := Classical.byContradiction fun nf => w (FanDistance.of_single nf 5)
  have no := apart_no_fan geo cov sparse h (s.free v h)
  exact (price_and_profile geo cov (s _ h) f no h bad).2 (by unfold due at pos; omega)

theorem short_rule (s : Separated G 4) (room : shortCost G < 12)
    (euler : (Fives G).card + 6 * (LargeFaces G).card = (Directions G).card + 12) :
    ∃ v, Seven G v := by
  classical
  by_contra fail
  have b := Finset.sum_le_sum (s := LargeFaces G) fun v a =>
    fee_charge geo cov sparse (v := v) (Finset.mem_filter.mp a).2 s
      (fun t => fail ⟨v,t⟩)
  have places : (Directions G).card = ∑ p ∈ LargeFaces G, G.degree p := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,← places] at b
  rw [shortCost,narrowFaces,Finset.sum_filter] at room
  have good := covered_total (G := G) (fun _ => s.touch geo cov)
  omega

end
end FourColor.Augment.Local.Straight.Surround
