import MettapediaFourColor.StraightPoleEndOut

/-!
# The charge on a neighbour cannot be claimed twice
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

namespace EndCount
open scoped Classical
theorem billed (pay : billTo G p x ≠ 0) :
    Heavy G p ∧ G.Adj p x ∧ (Continues G x → Branch G p) := by
  by_cases test : Heavy G p ∧ G.Adj p x
  · exact ⟨test.1,test.2,fun cx => by
      by_contra few
      simp [billTo,test,cx,few] at pay⟩
  simp [billTo,test] at pay

include geo in
theorem exclusive (h : Guards R) (blocked : ¬SmallMove geo)
    (dx : G.degree x = 5) (pay : billTo G p x ≠ 0)
    (other : billTo G q x ≠ 0) : p = q := by
  by_contra ne
  obtain ⟨hp,px,bp⟩ := billed pay
  obtain ⟨hq,qx,_⟩ := billed other
  have cp := (mem_low.mp hp.1).1
  have cq := (mem_low.mp hq.1).1
  have cx : Continues G x := ⟨dx,Finset.one_lt_card_iff.mpr ⟨p,q,
    mem_atFives.mpr ⟨px.symm,cp.1⟩,mem_atFives.mpr ⟨qx.symm,cq.1⟩,ne⟩⟩
  have pq := branch_stays geo h blocked hp.1 (bp cx) px dx qx.symm cq.1 ne
  exact Nat.not_lt_of_ge (beside_branch geo h blocked hp.1 (bp cx) pq cq) hq.2

include geo in
theorem bill_received (h : Guards R) (blocked : ¬SmallMove geo) (dx : G.degree x = 5)
    (due : owing G x ≠ 0) :
    2 * (if x ∈ low G then loss G x else 0) + owing G x ≤ 3 := by
  obtain ⟨p,pm,nonzero⟩ : ∃ p ∈ Fives G, billTo G p x ≠ 0 := by
    by_contra! none
    exact due (Finset.sum_eq_zero none)
  have eq : owing G x = billTo G p x :=
    Finset.sum_eq_single_of_mem p pm fun q _ ne => of_not_not fun other =>
      ne (exclusive geo h blocked dx other nonzero)
  rw [eq]
  obtain ⟨hp,px,bp⟩ := billed nonzero
  by_cases lowX : x ∈ low G
  · have cx := (mem_low.mp lowX).1
    have := beside_branch geo h blocked hp.1 (bp cx) px cx
    simp only [lowX,↓reduceIte,billTo,hp,px,true_and,cx,bp cx]
    omega
  have bound : billTo G p x ≤ 3 := by unfold billTo; split_ifs <;> decide
  simpa only [lowX,↓reduceIte,mul_zero,zero_add] using bound

include geo in
theorem balance_loss (h : Guards R) (blocked : ¬SmallMove geo)
    (rule : Closes G) (dx : G.degree x = 5) :
    2 * (if x ∈ low G then loss G x else 0) + owing G x ≤ 3 + outlay G x := by
  by_cases due : owing G x = 0
  · rw [due,add_zero]
    split
    next lx =>
      by_cases small : loss G x ≤ 1
      · omega
      exact bill_sent geo h blocked rule ⟨lx,by omega⟩
    omega
  exact (bill_received geo h blocked dx due).trans (Nat.le_add_right _ _)


end EndCount

end
end FourColor.Augment.Local.Straight.Surround
