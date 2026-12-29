import MettapediaFourColor.LocalPortLevyTriple

/-! # When a short pair can pass a request across a single gap -/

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

open Curvature.Seam (Gaps)
open Wheel.Parallel.Junction (backRow)

include geo
theorem seven_gap {r : Fin 7 → W} (g : Gaps R s) (o : RimAt R h r) (d : G.degree h = 7)
    (n : r 0 ∉ s) (a : r 1 ∈ s) (b : r 2 ∈ s) (e : r 5 ∈ s) (f : r 6 ∈ s) :
    bid G s h (r 1) = 0 := by
  have off : Discount G s h (r 1) := by
    refine ⟨_,n,o.spoke 0,(o.edge geo.triangular 0).symm,or_iff_not_imp_left.mpr fun t =>
      ⟨g.seven d o n a b e f (not_not.mp t),by omega⟩⟩
  simp [bid,d,off]

theorem eight_gap [Fintype W] {r : Fin 8 → W} (sub : s ⊆ Fives G)
    (g : Gaps R s) (o : RimAt R h r) (d : G.degree h = 8)
    (n : r 0 ∉ s) (a : r 1 ∈ s) (b : r 2 ∈ s) (e : ∀ i, 4 ≤ i.val → r i ∈ s) :
    bid G s h (r 1) = 0 := by
  have off : Discount G s h (r 1) := by
    refine ⟨_,n,o.spoke 0,(o.edge geo.triangular 0).symm,or_iff_not_imp_left.mpr fun t =>
      ⟨g.eight d o n a b e (not_not.mp t),?_⟩⟩
    intro _ w hw yw
    rcases EndCount.two_facets geo (o.spoke 0) (o.spoke 1) (o.edge geo.triangular 0)
      (o.spoke 7) (o.edge geo.triangular 7).symm (o.dist.ne (by decide)) hw yw with rfl|rfl
    · exact ⟨r 2,o.edge geo.triangular 1,o.spoke 2,(Finset.mem_filter.mp (sub b)).2⟩
    exact ⟨r 6,(o.edge geo.triangular 6).symm,o.spoke 6,
      (Finset.mem_filter.mp (sub (e 6 (by decide)))).2⟩
  simp [bid,d,off]

theorem nine_gap [Fintype W] {r : Fin 9 → W} (sub : s ⊆ Fives G)
    (g : Gaps R s) (o : RimAt R h r) (d : G.degree h = 9)
    (n : r 0 ∉ s) (a : r 1 ∈ s) (b : r 2 ∈ s) (e : ∀ i, 4 ≤ i.val → r i ∈ s) :
    bid G s h (r 1) = 1 := by
  have off : Discount G s h (r 1) := by
    refine ⟨_,n,o.spoke 0,(o.edge geo.triangular 0).symm,or_iff_not_imp_left.mpr fun t =>
      ⟨g.nine d o n a b e (not_not.mp t),?_⟩⟩
    intro _ w hw yw
    rcases EndCount.two_facets geo (o.spoke 0) (o.spoke 1) (o.edge geo.triangular 0)
      (o.spoke 8) (o.edge geo.triangular 8).symm (o.dist.ne (by decide)) hw yw with rfl|rfl
    · exact ⟨r 2,o.edge geo.triangular 1,o.spoke 2,(Finset.mem_filter.mp (sub b)).2⟩
    exact ⟨r 7,(o.edge geo.triangular 7).symm,o.spoke 7,
      (Finset.mem_filter.mp (sub (e 7 (by decide)))).2⟩
  simp [bid,d,off]

theorem dimer [Finite W] (o : RimAt R h r) (a : r 0 ∉ s) (b : r 3 ∉ s) :
    edge G s h (r 1) (r 2) ≤ bid G s h (r 1) + bid G s h (r 2) := by
  have three : (2 : Fin d) + 1 = 3 := by simpa using (Nat.cast_add (R := Fin d) 2 1).symm
  apply pair_fee
  · exact end_at geo (o.spoke 1) (o.spoke 0) (by simpa using (o.edge geo.triangular 0).symm) a
  exact end_at geo (o.spoke 2) (o.spoke 3) (by rw [← three]; exact o.edge geo.triangular _) b

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Levy
