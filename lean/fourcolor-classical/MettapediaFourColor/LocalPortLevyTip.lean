import MettapediaFourColor.LocalPortLevyClaims

/-! # A marked triangle with an attached branch -/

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

/-- Vertices of components that consist of a single triangle. -/
def detached (G : SimpleGraph W) (s : Finset W) :=
  s.filter fun p => ¬Ray.Fork G s p ∧ ∃ q ∈ s, ∃ x ∈ s,
    G.Adj p q ∧ G.Adj p x ∧ G.Adj q x ∧ ¬Ray.Fork G s q ∧ ¬Ray.Fork G s x

omit [G.LocallyFinite] [Fintype W] in
omit [DecidableEq W] in
theorem no_detached (k : Together G s) (many : 3 < s.card) : detached G s = ∅ := by
  classical
  have third {p a b v : W} (off : ¬Ray.Fork G s p) (ma : a ∈ s) (mb : b ∈ s)
      (pa : G.Adj p a) (pb : G.Adj p b) (ab : G.Adj a b)
      (mv : v ∈ s) (pv : G.Adj p v) : v = a ∨ v = b := by
    by_contra! diff
    have sub : ({v,a,b} : Finset W) ⊆ spokesIn G s p := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,mem_spokesIn]
      exact ⟨⟨mv,pv⟩,⟨ma,pa⟩,mb,pb⟩
    exact off (by simpa [Ray.Fork,ab.ne,diff.1,diff.2] using Finset.card_le_card sub)
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p h
  obtain ⟨a,l,q,b,x,c,pq,px,qx,m,n⟩ := Finset.mem_filter.mp h
  have sub : s ⊆ ({p,q,x} : Finset W) := by
    apply k _ ⟨p,a,by simp⟩
    intro i hi y hy e
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi ⊢
    rcases hi with rfl|rfl|rfl
    · exact .inr (third l b c pq px qx hy e)
    · exact (third m a c pq.symm qx px hy e).imp_right .inr
    exact (third n a b px.symm qx.symm pq hy e).imp_right .inl
  exact many.not_ge (by simpa [pq.ne,px.ne,qx.ne] using Finset.card_le_card sub)

include geo
omit [DecidableEq W] in
theorem tip_income (sub : s ⊆ Fives G) (clear : Ray.Clear R s)
    (m : p ∈ s) (n : q ∈ s) (e : G.Adj p q) (onEdge : Attached G s p q)
    (fq : Ray.Fork G s q) : ∃ h ∉ s, 2 ≤ bill G s h p := by
  obtain ⟨r,o,rfl⟩ := RimAt.around geo
    (show G.degree p = 5 from (Finset.mem_filter.mp (sub m)).2) e
  obtain ⟨h,out,hp,hq⟩ : ∃ h ∉ s, G.Adj h p ∧ G.Adj h (r 0) := by
    by_cases v : r 1 ∈ s
    · exact ⟨_,fun w : r 4 ∈ s => clear m (o.add 4) w n v,
        (o.spoke 4).symm,o.edge geo.triangular 4⟩
    exact ⟨_,v,(o.spoke 1).symm,(o.edge geo.triangular 0).symm⟩
  have inside := branch_mid geo sub clear n fq out hq
  refine ⟨h,out,le_trans ?_ (one n hp hq e)⟩
  by_cases mid : Inside G s h p
  · exact internal mid
  simp [fee,mid,inside,fq,onEdge]

omit [DecidableEq W] in
omit [Fintype W] in
theorem tip_weight [Finite W] (count : (spokesIn G s p).card = 2)
    (n : q ∈ s) (k : x ∈ s) (pq : G.Adj p q) (px : G.Adj p x) (qx : G.Adj q x) :
    2 ≤ weight G s p := by
  have lose {a b} (ma : a ∈ s) (mb : b ∈ s) (turn : Corner R p a b) :
      (starts R s p).card < (spokesIn G s p).card := by
    apply Finset.card_lt_card
    refine ⟨fun _ z => mem_spokesIn.mpr
      ⟨(mem_starts.mp z).1,(mem_starts.mp z).2.choose_spec.1.1⟩,?_⟩
    intro bad
    obtain ⟨_,v,r,out⟩ := mem_starts.mp (bad (mem_spokesIn.mpr ⟨ma,turn.1⟩))
    exact out ((corner_right_unique turn r) ▸ mb)
  have := (geo.triangle_facial _ _ _ pq qx px.symm).elim (lose n k) (lose k n)
  rw [measure geo]
  omega

theorem tip (sub : s ⊆ Fives G) (clear : Ray.Clear R s)
    (m : p ∈ s) (count : (spokesIn G s p).card = 2)
    (n : q ∈ s) (k : x ∈ s) (pq : G.Adj p q) (px : G.Adj p x) (qx : G.Adj q x)
    (good : p ∉ detached G s) : Paid G s p := by
  have w := tip_weight geo count n k pq px qx
  have gain : ∃ h ∉ s, 2 ≤ bill G s h p := by
    by_cases f : Ray.Fork G s q
    · exact tip_income geo sub clear m n pq ⟨x,k,px,qx⟩ f
    by_cases u : Ray.Fork G s x
    · exact tip_income geo sub clear m k px ⟨q,n,pq,qx.symm⟩ u
    exact (good (Finset.mem_filter.mpr
      ⟨m,by unfold Ray.Fork; omega,q,n,x,k,pq,px,qx,f,u⟩)).elim
  obtain ⟨h,a,b⟩ := gain
  have := b.trans (single a)
  unfold Paid
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Levy
