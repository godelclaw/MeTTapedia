import MettapediaFourColor.LocalPortSeamGap
import MettapediaFourColor.LocalPortSeamPayment
import MettapediaFourColor.LocalPortJunctionStars
import MettapediaFourColor.StraightPoleLossRim

/-!
# Reading the other side of a row of fives
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Seam
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {s : Finset W} {h p q x y z u v a b c e f j : W}
  [Fintype W] [G.LocallyFinite] [DecidableEq W] (geo : WheelGeometricDomain.Data R)
  {d : ℕ} [NeZero d] {r : Fin d → W}


open Straight.Surround Straight.Surround.LeafPay
open Wheel.Parallel Wheel.Parallel.Plate Wheel.Parallel.Junction

def Active (s : Finset W) (r : Fin d → W) (i : Fin d) : Prop :=
  r (i - 1) ∈ s ∧ r i ∈ s ∧ r (i + 1) ∈ s ∧ r (i + 1 + 1) ∈ s

def Opposite (R : Data G) (r Z : Fin d → W) : Prop :=
  ∀ i, Corner R (r i) (r (i + 1)) (Z i)

def Shield (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) :=
  ∀ ⦃v p y q⦄, 7 ≤ G.degree v →
    G.Adj v p → G.Adj v y → G.Adj v q → G.Adj y p → G.Adj y q → p ≠ q →
    p ∈ s → y ∈ s → q ∈ s → JointAt G y

variable {Z : Fin d → W} {i : Fin d}
include geo
omit [DecidableEq W] in
omit [Fintype W] in
theorem second_row [Finite W] (o : RimAt R h r) : ∃ Z, Opposite R r Z := by
  choose Z c using fun i => Curvature.prev geo (o.edge geo.triangular i)
  exact ⟨Z,c⟩

omit [DecidableEq W] in
omit [Fintype W] in
theorem surround [Finite W] (o : RimAt R h r) (op : Opposite R r Z) (five : G.degree (r i) = 5) :
    RimAt R (r i) ![h,r (i - 1),Z (i - 1),Z i,r (i + 1)] := by
  have a := o.order (i - 1)
  have f := op (i - 1)
  rw [sub_add_cancel] at a f
  obtain ⟨l,t,b⟩ := Wheel.Parallel.Junction.spoke geo five a (o.order i)
  have m : Corner R (r i) l (r (i - 1)) := b.order 1
  have n : Corner R (r i) (r (i + 1)) t := b.order 3
  have el := corner_left_unique m (f.rotate R geo.triangular)
  have et := corner_right_unique n (op i)
  subst l t
  exact b

omit [Fintype W] [DecidableEq W] in
theorem internal [Finite W] (k : Strip G s) (o : RimAt R h r) (op : Opposite R r Z)
    (a : Active s r i) :
    View R s (Z i) (Z (i + 1)) (r (i + 1)) (r i) (Z (i - 1)) ∧
    Z i ∉ s ∧ 6 ≤ G.degree (Z i) := by
  obtain ⟨ma,mp,mq,mb⟩ := a
  have l := surround geo o op (k.five mp)
  have t := surround geo o op (k.five mq)
  rw [add_sub_cancel_right] at t
  have lp : G.Adj (r i) (Z i) := l.spoke 3
  have vp : G.Adj (r i) (Z (i - 1)) := l.spoke 2
  have tq : G.Adj (r (i + 1)) (Z i) := t.spoke 2
  have uq : G.Adj (r (i + 1)) (Z (i + 1)) := t.spoke 3
  have av : G.Adj (r (i - 1)) (Z (i - 1)) := l.edge geo.triangular 1
  have ub : G.Adj (Z (i + 1)) (r (i + 1 + 1)) := t.edge geo.triangular 3
  have za := k.free mp mq (o.edge geo.triangular i) lp tq
  have zu := k.free mq mb (t.spoke 4) uq ub.symm
  have zv := k.free mp ma (l.spoke 1) vp av
  have left : Corner R (r (i + 1)) (Z (i + 1)) (Z i) := t.order 2
  have right : Corner R (r i) (Z i) (Z (i - 1)) := l.order 2
  exact ⟨⟨(left.rotate R geo.triangular).rotate R geo.triangular,
      ((op i).rotate R geo.triangular).rotate R geo.triangular,
      right.rotate R geo.triangular,zu,mq,mp,zv,
      ⟨_,t.spoke 4,ub,k.five mb⟩,⟨_,l.spoke 1,av.symm,k.five ma⟩⟩,
    za,k.border mp lp za⟩

omit [Fintype W] [DecidableEq W] in
theorem no_sixes [Finite W] (k : Strip G s) (a : Shield G s) (o : RimAt R h r) (op : Opposite R r Z)
    (hi : 7 ≤ G.degree h) (m : Active s r i) (x : G.degree (Z i) = 6)
    (y : G.degree (Z (i + 1)) = 6) : False := by
  obtain ⟨_,mp,mq,mb⟩ := m
  have t := surround geo o op (k.five mq)
  rw [add_sub_cancel_right] at t
  have ne : r i ≠ r (i + 1 + 1) := t.dist.ne (by decide : (1:Fin 5) ≠ 4)
  obtain ⟨u,v,b,e,n,f,q⟩ :=
    a hi (o.spoke i) (o.spoke (i + 1)) (o.spoke (i + 1 + 1)) (t.spoke 1) (t.spoke 4) ne mp mq mb
  have only (z) (e : G.Adj (r (i + 1)) z) (n : 7 ≤ G.degree z) : z = h := by
    obtain ⟨j,rfl⟩ := t.covers e
    fin_cases j <;> simp [k.five mb,k.five mp,x,y] at n ⊢
  exact b ((only _ e n).trans (only _ f q).symm)

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Seam
