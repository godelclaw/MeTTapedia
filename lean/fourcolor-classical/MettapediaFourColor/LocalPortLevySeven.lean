import MettapediaFourColor.LocalPortLevyCircle

/-! # The two ways to fill a seven-spoke rim without four successive marks -/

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

open Wheel.Parallel.Junction (backRow)
variable {r : Fin 7 → W} [Fintype W]

include geo
theorem seven_triple (sub : s ⊆ Fives G) (clear : Ray.Clear R s)
    (clean : Curvature.Seam.Clear R s) (out : h ∉ s) (deg : G.degree h = 7)
    (avoid : ¬Ray.Row R s) (o : RimAt R h r) (a : r 1 ∈ s) (m : r 2 ∈ s) (b : r 3 ∈ s) :
    cost G s h ≤ 6 := by
  have far {w : Fin 7 → W} (l : RimAt R h w) (i : w 0 ∈ s) (j : w 1 ∈ s)
      (k : w 2 ∈ s) (t : w 3 ∈ s) : False := by
    refine avoid ⟨_,_,deg,by decide,by decide,inferInstance,_,l,?_⟩
    intro u v
    fin_cases u <;> first | assumption | contradiction
  have n : r 0 ∉ s := fun i => far o i a m b
  have t : r 4 ∉ s := fun i => far (o.add 1) a m b i
  have short : edge G s h (r 5) (r 6) = 0 := by
    by_cases c : r 5 ∈ s
    · by_cases e : r 6 ∈ s
      · have left : bid G s h (r 5) = 0 :=
          seven_gap geo clean.localGaps (o.add 4) deg t c e m b
        have right : bid G s h (r 6) = 0 :=
          seven_gap (reflect_geo geo) clean.reverse (backRow o 0) deg n e c m a
        exact Nat.eq_zero_of_le_zero ((show edge G s h (r 5) (r 6) ≤
          bid G s h (r 5) + bid G s h (r 6) from dimer geo (o.add 4) t n).trans
          (by rw [left,right]))
      exact last_off e
    exact off c
  have k := o.edge geo.triangular
  have cap := triple geo sub clear out deg a m b (o.spoke 1) (o.spoke 2) (o.spoke 3)
    (k 1).symm (k 2) (o.dist.ne (by decide))
    (end_at geo (o.spoke 1) (o.spoke 0) (k 0).symm n)
    (end_at geo (o.spoke 3) (o.spoke 4) (k 3) t)
  rw [seven_sum geo o,off n,last_off t,off t,short,last_off n]
  omega

omit [Fintype W] in
theorem seven_pair [Finite W] (clean : Curvature.Seam.Clear R s) (deg : G.degree h = 7)
    (sep : ∀ {w : Fin 7 → W}, RimAt R h w → w 1 ∈ s → w 2 ∈ s → w 3 ∈ s → False)
    (o : RimAt R h r) (a : r 1 ∈ s) (b : r 2 ∈ s) : cost G s h ≤ 6 := by
  have n : r 0 ∉ s := fun i => sep (o.add 6) i a b
  have t : r 3 ∉ s := sep o a b
  have near := dimer geo o n t
  have one : bid G s h (r 1) ≤ 2 := bid_le
  have two : bid G s h (r 2) ≤ 2 := bid_le
  rw [seven_sum geo o,off n,last_off t,off t,last_off n]
  by_cases k : r 5 ∈ s
  · have five : bid G s h (r 5) ≤ 2 := bid_le
    by_cases u : r 4 ∈ s
    · have v : r 6 ∉ s := sep (o.add 3) u k
      have l : bid G s h (r 4) = 0 :=
        seven_gap geo clean.localGaps (o.add 3) deg t u k a b
      have e : bid G s h (r 2) = 0 :=
        seven_gap (reflect_geo geo) clean.reverse (backRow o 3) deg t b a k u
      have other : edge G s h (r 4) (r 5) ≤ bid G s h (r 4) + bid G s h (r 5) :=
        dimer geo (o.add 3) t v
      rw [last_off v]
      omega
    rw [off u]
    by_cases v : r 6 ∈ s
    · have l : bid G s h (r 1) = 0 := seven_gap geo clean.localGaps o deg n a b k v
      have e : bid G s h (r 6) = 0 :=
        seven_gap (reflect_geo geo) clean.reverse (backRow o 0) deg n v k b a
      have other : edge G s h (r 5) (r 6) ≤ bid G s h (r 5) + bid G s h (r 6) :=
        dimer geo (o.add 4) u n
      omega
    rw [last_off v]
    omega
  rw [last_off k,off k]
  omega

theorem seven (sub : s ⊆ Fives G) (clear : Ray.Clear R s)
    (clean : Curvature.Seam.Clear R s) (out : h ∉ s) (deg : G.degree h = 7)
    (avoid : ¬Ray.Row R s) (o : RimAt R h r) : cost G s h ≤ 6 := by
  by_contra! high
  have sep {w : Fin 7 → W} (l : RimAt R h w) (a : w 1 ∈ s) (b : w 2 ∈ s)
      (c : w 3 ∈ s) : False :=
    high.not_ge (seven_triple geo sub clear clean out deg avoid l a b c)
  obtain ⟨i,m,n⟩ : ∃ i, r i ∈ s ∧ r (i+1) ∈ s := by
    by_contra! no
    apply high.not_ge
    rw [read geo o,Finset.sum_eq_zero]
    · decide
    intro i _
    by_cases m : r i ∈ s
    · exact last_off (no i m)
    exact off m
  have l := o.add (i-1)
  apply high.not_ge
  apply seven_pair geo clean deg sep l
  · rwa [add_comm,sub_add_cancel]
  rw [show (2 : Fin 7) = 1+1 by decide,add_comm,← add_assoc,sub_add_cancel]
  exact n

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Levy
