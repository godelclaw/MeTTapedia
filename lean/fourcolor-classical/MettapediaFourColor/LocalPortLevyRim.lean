import MettapediaFourColor.LocalPortLevyEdge

/-! # Reading both directional fees once on each edge of the actual rim -/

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

def portion (R : Data G) (s : Finset W) (h p q : W) : ℕ :=
  if Corner R h p q then fee G s h p q else 0

def reversePart (R : Data G) (s : Finset W) (h p q : W) : ℕ :=
  if Corner R h p q then fee G s h q p else 0

include geo
theorem separate [Finite W] :
    due G s h p q = portion R s h p q + reversePart R s h q p := by
  by_cases a : Corner R h p q
  · have adj := (Corner.rotate R geo.triangular a).1
    simp [due,portion,reversePart,a,a.1,a.2.1,adj,one_way geo a]
  by_cases b : Corner R h q p
  · have adj := (Corner.rotate R geo.triangular b).1
    simp [due,portion,reversePart,b,b.1,b.2.1,adj.symm,a]
  have no : ¬(G.Adj h p ∧ G.Adj h q ∧ G.Adj p q) :=
    fun m => (geo.triangle_facial _ _ _ m.1 m.2.2 m.2.1.symm).elim a b
  simp [due,portion,reversePart,a,b,no]

theorem read [Finite W] (o : RimAt R h r) :
    cost G s h = ∑ i, edge G s h (r i) (r (i+1)) := by
  classical
  let := Fintype.ofFinite W
  let f (p q : W) := if Corner R h q p then edge G s h p q else 0
  unfold cost bill
  simp only [separate geo,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun p q => portion R s h p q),← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib]
  have all : (∑ p ∈ s, ∑ q ∈ s, (portion R s h q p + reversePart R s h q p)) =
      ∑ p, ∑ q, f p q := by
    calc
      _ = ∑ p ∈ s, ∑ q ∈ s, f p q := by
        refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
        simp only [portion,reversePart,f,edge,hp,hq,true_and,ite_true]
        split <;> omega
      _ = ∑ p ∈ s, ∑ q, f p q := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_subset (Finset.subset_univ _) ?_
        intro q _ u
        simp [f,last_off u]
      _ = _ := Finset.sum_subset (Finset.subset_univ _) fun p _ u => by simp [f,off u]
  rw [all,← Finset.sum_subset (s₁ := Finset.univ.image r) (Finset.subset_univ _)
    (f := fun p => ∑ q, f p q) (by
      intro p _ n
      refine Finset.sum_eq_zero fun q _ => ?_
      have no : ¬Corner R h q p := by
        intro a
        obtain ⟨i,rfl⟩ := o.covers a.2.1
        exact n (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      simp [f,no]), Finset.sum_image o.dist.injOn]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (r (i+1))]
  · simp [f,o.order i]
  · intro p _ ne
    have no : ¬Corner R h p (r i) := fun c => ne (corner_left_unique c (o.order i))
    simp [f,no]
  simp

/-- A gap on either side suffices to rule out an interior position. -/
theorem end_at [Finite W] (hp : G.Adj h p) (hy : G.Adj h y) (py : G.Adj p y) (gap : y ∉ s) :
    ¬Inside G s h p := by
  let := Fintype.ofFinite W
  rintro ⟨a,ma,b,mb,ha,hb,pa,pb,n⟩
  rcases EndCount.two_facets geo hp ha pa hb pb n hy py with rfl|rfl <;> contradiction

omit geo [G.LocallyFinite] in
theorem mid_at (a : x ∈ s) (b : y ∈ s) (hx : G.Adj h x) (hy : G.Adj h y)
    (px : G.Adj p x) (py : G.Adj p y) (n : x ≠ y) : Inside G s h p :=
  ⟨x,a,y,b,hx,hy,px,py,n⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Levy
