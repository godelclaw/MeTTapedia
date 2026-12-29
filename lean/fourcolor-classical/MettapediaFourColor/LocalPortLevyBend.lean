import MettapediaFourColor.LocalPortLevyBid

/-! # A bend obtains six half-units, on the central rim or across its other two sides -/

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
variable (sub : s ⊆ Fives G) (closed : Ray.Closed G s)
  (clear : Ray.Clear R s) (avoid : ¬Ray.Row R s) (safe : ¬Elbow R s)
include geo sub closed avoid safe

theorem bend {r : Fin 5 → W} (o : RimAt R p r) (mp : p ∈ s)
    (l : r 1 ∈ s) (u : r 4 ∈ s) (n : r 0 ∉ s) (a : r 2 ∉ s) (b : r 3 ∉ s)
    (count : (spokesIn G s p).card = 2) : Paid G s p := by
  have t := o.edge geo.triangular
  have inside : Inside G s (r 0) p :=
    mid_at l u (t 0) (t 4).symm (o.spoke 1) (o.spoke 4) (o.dist.ne (by decide))
  have base := two l u (o.spoke 0).symm (t 0) (t 4).symm (o.spoke 1) (o.spoke 4)
    (o.dist.ne (by decide))
  have not_fork : ¬Ray.Fork G s p := by unfold Ray.Fork; omega
  have gain : 6 ≤ income G s p := by
    by_cases small : G.degree (r 0) = 7
    · have off1 : ¬Inside G s (r 0) (r 1) :=
        no_four geo avoid small mp (o.spoke 0).symm (t 0) (o.spoke 1) inside
      have off4 : ¬Inside G s (r 0) (r 4) :=
        no_four geo avoid small mp (o.spoke 0).symm (t 4).symm (o.spoke 4) inside
      apply le_trans _ (base.trans (single n))
      simp [fee,inside,off1,off4,small,not_fork]
    by_cases left : Inside G s (r 0) (r 1)
    · by_cases right : Inside G s (r 0) (r 4)
      · have take := adjacent_bids geo sub closed safe o mp l u a b left right
        exact (Nat.add_le_add (middle (o.spoke 0).symm inside) take).trans
          (collect_three n a b (o.dist.ne (by decide)) (o.dist.ne (by decide))
            (o.dist.ne (by decide)))
      apply le_trans _ (base.trans (single n))
      simp [fee,inside,left,right,small,not_fork]
    have more := internal (q := r 4) inside
    have eq : fee G s (r 0) p (r 1) = 4 := by simp [fee,inside,left,small,not_fork]
    apply le_trans _ (base.trans (single n))
    omega
  have run : (starts R s p).card ≤ (spokesIn G s p).card :=
    Finset.card_le_card fun _ z => mem_spokesIn.mpr
      ⟨(mem_starts.mp z).1,(mem_starts.mp z).2.choose_spec.1.1⟩
  rw [Paid,measure geo]
  omega

include clear
theorem paid (m : p ∈ s) (good : p ∉ detached G s) : Paid G s p := by
  by_cases small : (spokesIn G s p).card ≤ 1
  · exact leaf geo small
  by_cases f : Ray.Fork G s p
  · exact branch geo sub clear m f
  have count : (spokesIn G s p).card = 2 := by unfold Ray.Fork at f; omega
  obtain ⟨q,mq,x,mx,ne⟩ := Finset.one_lt_card.mp (lt_of_not_ge small)
  obtain ⟨a,pq⟩ := mem_spokesIn.mp mq
  obtain ⟨b,px⟩ := mem_spokesIn.mp mx
  by_cases joint : G.Adj q x
  · exact tip geo sub clear m count a b pq px joint good
  have all : ({q,x} : Finset W) = spokesIn G s p :=
    Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff,mq,mx]) (by simp [count,ne])
  obtain ⟨r,o,rfl⟩ := RimAt.around geo
    (show G.degree p = 5 from (Finset.mem_filter.mp (sub m)).2) pq
  obtain ⟨j,rfl⟩ := o.covers px
  have gap (i : Fin 5) (d : i ≠ 0) (e : i ≠ j) : r i ∉ s := by
    intro w
    have z := mem_spokesIn.mpr ⟨w,o.spoke i⟩
    rw [← all,Finset.mem_insert,Finset.mem_singleton] at z
    exact z.elim (fun h => d (o.dist h)) (fun h => e (o.dist h))
  fin_cases j
  · exact (ne rfl).elim
  · exact (joint (o.edge geo.triangular 0)).elim
  · exact bend geo sub closed avoid safe (o.add 1) m b a (gap 1 (by decide) (by decide))
      (gap 3 (by decide) (by decide)) (gap 4 (by decide) (by decide)) count
  · exact bend geo sub closed avoid safe (o.add 4) m a b (gap 4 (by decide) (by decide))
      (gap 1 (by decide) (by decide)) (gap 2 (by decide) (by decide)) count
  exact (joint (o.edge geo.triangular 4).symm).elim

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Levy
