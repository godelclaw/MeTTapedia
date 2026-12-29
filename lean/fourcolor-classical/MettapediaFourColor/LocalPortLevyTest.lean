import MettapediaFourColor.LocalPortLevyBend

/-! # A topological test for the existence of a repair -/

namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Levy
open SimpleGraph Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
open FourColor.Augment.Local.Port.Height.Flood (Fives)
open Straight.Surround Straight.Surround.LeafPay Wheel.Parallel Wheel.Parallel.Plate
open Curvature.Seam (Heavy Tips)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {s t : Finset W} {h p q x y z u v a b c e f j : W}
  [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
  {d : ℕ} [NeZero d] {r : Fin d → W}

variable [Fintype W] [DecidableEq W]

/-- Every part of the test is determined by the uncoloured graph. -/
def balance (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) : ℤ :=
  total G s + 6 * (holes G s).card + (detached G s).card + 3 * (Fives G \ s).card

include geo
theorem requests (sub : s ⊆ Fives G) (closed : Ray.Closed G s)
    (clear : Ray.Clear R s) (avoid : ¬Ray.Row R s) (safe : ¬Elbow R s) :
    6 * (s.card : ℤ) ≤ (∑ p ∈ s, income G s p : ℕ) + 2 * total G s +
      2 * (detached G s).card := by
  have each (p) (m : p ∈ s) :
      6 ≤ ((income G s p : ℕ) : ℤ) + 2 * weight G s p +
      (if p ∈ detached G s then (2 : ℤ) else 0) := by
    by_cases good : p ∈ detached G s
    · obtain ⟨_,f,q,n,x,k,pq,px,qx,_⟩ := Finset.mem_filter.mp good
      have count : (spokesIn G s p).card = 2 := by
        have := Ray.pair n k pq px qx.ne
        unfold Ray.Fork at f
        omega
      have := tip_weight geo count n k pq px qx
      rw [ite_eq_left good]
      omega
    rw [ite_eq_right good,add_zero]
    exact paid geo sub closed clear avoid safe m good
  have claim := Finset.sum_le_sum (s := s) each
  have eq : (s.filter fun p => p ∈ detached G s) = detached G s := by
    ext x; simp [detached]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,eq,← Finset.mul_sum,
    Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,← Nat.cast_sum] at claim
  rw [mul_comm (6 : ℤ),mul_comm (2 : ℤ) ↑(detached G s).card]
  exact claim

/-- Absent a short repair or a blocked gap, the total is at least 36.
No assumption of connectedness of the marked set is needed. -/
theorem necessary (e : Euler G) (sub : s ⊆ Fives G) (closed : Ray.Closed G s)
    (clear : Ray.Clear R s) (clean : Curvature.Seam.Clear R s)
    (avoid : ¬Ray.Row R s) (skip : ¬Broken R s) (safe : ¬Elbow R s) :
    36 ≤ balance G s := by
  have demand := requests geo sub closed clear avoid safe
  have supply := pool geo e sub closed clear clean avoid skip
  have rest := Finset.card_sdiff_add_card_eq_card sub
  unfold balance
  omega

theorem connected (c : G.Preconnected) (e : Euler G) (k : Together G s)
    (sub : s ⊆ Fives G) (few : (Fives G \ s).card < 8) :
    balance G s < 36 := by
  have := fives_of_euler geo e
  have := Finset.card_sdiff_add_card_eq_card sub
  have a := filled_bound geo k c e (Finset.card_pos.mp (by omega))
  rw [balance,no_detached k (by omega),Finset.card_empty]
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Levy
