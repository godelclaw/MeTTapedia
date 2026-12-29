import MettapediaFourColor.LocalPortLevyTip

/-! # A spoke internal on both sides must be a branch -/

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

variable [Fintype W]

include geo
omit [Fintype W] in
theorem marked [Finite W] (i : Inside G s h p) (e : G.Adj h p)
    (hx : G.Adj h x) (px : G.Adj p x) : x ∈ s := by
  by_contra v
  exact end_at geo e hx px v i

theorem double_inside (sub : s ⊆ Fives G) (a : q ∈ s)
    (n : h ≠ y) (hy : G.Adj h q) (yq : G.Adj y q)
    (first : Inside G s h q) (second : Inside G s y q) : Ray.Fork G s q := by
  classical
  obtain ⟨r,o,rfl⟩ := RimAt.around geo
    (show G.degree q = 5 from (Finset.mem_filter.mp (sub a)).2) hy.symm
  have t := o.edge geo.triangular
  have f : r 1 ∈ s := marked geo first hy (t 0) (o.spoke _)
  have l : r 4 ∈ s := marked geo first hy (t 4).symm (o.spoke _)
  have claim (j : Fin 5) (m : r j ∈ s) (x : j ≠ 1) (z : j ≠ 4) : Ray.Fork G s q := by
    have le : ({r j,r 1,r 4} : Finset W) ⊆ spokesIn G s q := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,mem_spokesIn]
      exact ⟨⟨m,o.spoke _⟩,⟨f,o.spoke _⟩,l,o.spoke _⟩
    simpa [Ray.Fork,o.dist.ne x,o.dist.ne z,o.dist.ne (by decide : (1:Fin 5) ≠ 4)] using
      Finset.card_le_card le
  obtain ⟨j,rfl⟩ := o.covers yq.symm
  fin_cases j
  · exact (n rfl).elim
  · exact claim 2 (marked geo second yq (t 1) (o.spoke _)) (by decide) (by decide)
  · exact claim 3 (marked geo second yq (t 2) (o.spoke _)) (by decide) (by decide)
  · exact claim 2 (marked geo second yq (t 2).symm (o.spoke _)) (by decide) (by decide)
  exact claim 3 (marked geo second yq (t 3).symm (o.spoke _)) (by decide) (by decide)

omit [Fintype W] in
theorem no_four [Finite W] (avoid : ¬Ray.Row R s) (d : G.degree h = 7)
    (a : p ∈ s) (hp : G.Adj h p) (hq : G.Adj h q) (pq : G.Adj p q)
    (i : Inside G s h p) (j : Inside G s h q) : False := by
  obtain ⟨r,o,rfl⟩ := RimAt.around geo d hp
  have t := o.edge geo.triangular
  have f : r 1 ∈ s := marked geo i hp (o.spoke _) (t 0)
  have l : r 6 ∈ s := marked geo i hp (o.spoke _) (t 6).symm
  have done {w : Fin 7 → W} (o' : RimAt R h w)
      (a : w 0 ∈ s) (b : w 1 ∈ s) (c : w 2 ∈ s) (e : w 3 ∈ s) : False := by
    refine avoid ⟨_,_,d,by decide,by decide,inferInstance,_,o',?_⟩
    intro k v
    fin_cases k <;> first | assumption | contradiction
  let := Fintype.ofFinite W
  rcases EndCount.two_facets geo hp (o.spoke 1) (t 0) (o.spoke 6)
    (t 6).symm (o.dist.ne (by decide)) hq pq with rfl|rfl
  · exact done (o.add 6) l a f (marked geo j hq (o.spoke 2) (t 1))
  exact done (o.add 5) (marked geo j hq (o.spoke 5) (t 5).symm) l a f

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Levy
