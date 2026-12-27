import MettapediaFourColor.StraightPoleFour

/-!
# The remaining charge requires a pair of companions at distance five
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

open Classical in
def narrowFaces (G : SimpleGraph W) [Fintype W] [G.LocallyFinite] :=
  (LargeFaces G).filter fun v => ¬FanDistance G v 5

def narrowCost (G : SimpleGraph W) [Fintype W] [G.LocallyFinite] :=
  ∑ v ∈ narrowFaces G, capacity (G.degree v)

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v : W}
    (cov : Covered G) (sparse : Sparse G)

theorem mem_narrow : v ∈ narrowFaces G ↔ 7 ≤ G.degree v ∧ ¬FanDistance G v 5 := by
  classical
  simp [narrowFaces,LargeFaces]

omit [Fintype W] in
theorem Separated.four (s : Separated G 5) : Separated G 4 :=
  fun a d => (s a d).weaken (by decide)

theorem Separated.zero (s : Separated G 5) : narrowCost G = 0 := by
  have e : narrowFaces G = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun v m =>
      (mem_narrow.mp m).2 (s v (mem_narrow.mp m).1)
  simp [narrowCost,e]

include geo cov sparse
open Classical in
theorem narrow_charge (h : 7 ≤ G.degree v) (s : Separated G 4) (bad : ¬Seven G v) :
    (∑ p ∈ rim_fives G v, share G p) + 12 ≤
      2 * G.degree v + 2 * (if ¬FanDistance G v 5 then capacity (G.degree v) else 0) := by
  by_cases f : Fork G v
  · by_cases w : FanDistance G v 5
    · have r := distant_price geo cov (apart_no_fan geo cov sparse h (s.free v h)) w
        (w.distant f) h bad
      have l := Finset.sum_le_sum (s := rim_fives G v) fun p _ =>
        show share G p ≤ 2 by unfold share; split <;> omega
      rw [Finset.sum_const,smul_eq_mul] at l
      omega
    simpa [f,w] using branch_cost geo cov sparse h s.free bad
  have t := single_total geo cov f sparse h bad
  omega

theorem narrow_rule (s : Separated G 4) (room : narrowCost G < 12)
    (euler : (Fives G).card + 6 * (LargeFaces G).card = (Directions G).card + 12) :
    ∃ v, Seven G v := by
  classical
  by_contra fail
  have b := Finset.sum_le_sum (s := LargeFaces G) fun v a =>
    narrow_charge geo cov sparse (v := v) (Finset.mem_filter.mp a).2 s
      (fun t => fail ⟨v,t⟩)
  have places : (Directions G).card = ∑ p ∈ LargeFaces G, G.degree p := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,← places] at b
  rw [narrowCost,narrowFaces,Finset.sum_filter] at room
  have good := covered_total (G := G) (fun _ => s.touch geo cov)
  omega

end
end FourColor.Augment.Local.Straight.Surround
