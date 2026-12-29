import MettapediaFourColor.LocalPortLevyDiscount

/-! # Small rims with at most seven spokes -/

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

include geo
theorem seven_sum [Finite W] {r : Fin 7 → W} (o : RimAt R h r) :
    cost G s h =
      edge G s h (r 0) (r 1) +
      edge G s h (r 1) (r 2) +
      edge G s h (r 2) (r 3) +
      edge G s h (r 3) (r 4) +
      edge G s h (r 4) (r 5) +
      edge G s h (r 5) (r 6) +
      edge G s h (r 6) (r 0) := by
  rw [read geo o]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,add_assoc]
  rfl

theorem eight_sum [Finite W] {r : Fin 8 → W} (o : RimAt R h r) :
    cost G s h =
      edge G s h (r 0) (r 1) +
      edge G s h (r 1) (r 2) +
      edge G s h (r 2) (r 3) +
      edge G s h (r 3) (r 4) +
      edge G s h (r 4) (r 5) +
      edge G s h (r 5) (r 6) +
      edge G s h (r 6) (r 7) +
      edge G s h (r 7) (r 0) := by
  rw [read geo o]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,add_assoc]
  rfl

theorem nine_sum [Finite W] {r : Fin 9 → W} (o : RimAt R h r) :
    cost G s h =
      edge G s h (r 0) (r 1) +
      edge G s h (r 1) (r 2) +
      edge G s h (r 2) (r 3) +
      edge G s h (r 3) (r 4) +
      edge G s h (r 4) (r 5) +
      edge G s h (r 5) (r 6) +
      edge G s h (r 6) (r 7) +
      edge G s h (r 7) (r 8) +
      edge G s h (r 8) (r 0) := by
  rw [read geo o]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,add_assoc]
  rfl

theorem six [Finite W] (d : G.degree h = 6) (avoid : ¬Ray.Row R s) (o : RimAt R h r) :
    cost G s h = 0 := by
  rw [read geo o]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases a : r i ∈ s
  · by_cases b : r (i+1) ∈ s
    · have low : ¬Inside G s h (r i) ∧ ¬Inside G s h (r (i+1)) := by
        have short {p} (m : p ∈ s) (e : G.Adj h p) : ¬Inside G s h p := by
          intro t
          obtain ⟨w,z,eq⟩ := RimAt.around geo d e
          have all (j) (adj : G.Adj (w 0) (w j)) : w j ∈ s := by
            by_contra n
            apply end_at geo e (z.spoke j) (eq ▸ adj) n t
          apply avoid
          refine ⟨_,_,d,by decide,by decide,inferInstance,_,z.add 5,?_⟩
          intro j l
          fin_cases j
          · exact all 5 (z.edge geo.triangular 5).symm
          · exact eq.symm ▸ m
          · exact all 1 (z.edge geo.triangular 0)
          all_goals contradiction
        exact ⟨short a (o.spoke i),short b (o.spoke _)⟩
      exact Nat.eq_zero_of_le_zero ((pair_fee low.1 low.2).trans (by simp [bid,d]))
    exact last_off b
  exact off a

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Levy
