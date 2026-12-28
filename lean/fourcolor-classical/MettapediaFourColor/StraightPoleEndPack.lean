import MettapediaFourColor.StraightPoleEndGroup

/-!
# Packing the missing directions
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
open Selection

def hotLoss (G : SimpleGraph W) [G.LocallyFinite] :=
  ∑ p ∈ (active G).filter (SeesEight G), loss G p

def isolated (G : SimpleGraph W) [G.LocallyFinite] :=
  ((Fives G).filter fun p => (atFives G p).card = 0).card

include geo in
theorem pack (h : Guards R) (blocked : ¬SmallMove geo)
    (rule : Closes G) {I : Finset W} (opt : Best G (low G) (fun _ => 0) I) :
    ∑ y ∈ low G, loss G y ≤ 6 * I.card := by
  let f (x y : W) := if y ∈ group G x then loss G y else 0
  have one (y) (hy : y ∈ low G) : loss G y ≤ ∑ x ∈ I, f x y := by
    have find : ∃ x ∈ I, y ∈ group G x := by
      by_cases inside : y ∈ I
      · exact ⟨y,inside,Finset.mem_insert_self _ _⟩
      obtain ⟨x,hx,e⟩ := opt.covers hy inside
      exact ⟨x,hx,(member (opt.subset hx)).mpr ⟨hy,.inr e.symm⟩⟩
    obtain ⟨x,xI,inGroup⟩ := find
    have cmp := Finset.single_le_sum (f := fun z => f z y) (fun _ _ => Nat.zero_le _) xI
    simpa only [f,ite_eq_left inGroup] using cmp
  have per (x) (hx : x ∈ I) : ∑ y ∈ low G, f x y ≤ 6 := by
    have eq : (low G).filter (· ∈ group G x) = group G x := by
      ext y
      simp only [Finset.mem_filter,and_iff_right_iff_imp]
      exact fun m => ((member (opt.subset hx)).mp m).1
    unfold f
    rw [← Finset.sum_filter,eq]
    exact group_loss geo h blocked rule (opt.subset hx)
  have total := Finset.sum_le_sum one
  rw [Finset.sum_comm] at total
  have done := total.trans (Finset.sum_le_sum per)
  rwa [Finset.sum_const,smul_eq_mul,mul_comm] at done

include geo in
theorem sent :
    4 * (Fives G).card + isolated G ≤
      (∑ p ∈ Fives G, castVotes G p) + (∑ p ∈ low G, loss G p) + hotLoss G := by
  have per (p) (m : p ∈ Fives G) :
      4 + (if (atFives G p).card = 0 then 1 else 0) ≤ castVotes G p + loss G p := by
    split
    next eq => rw [(short geo (Finset.mem_filter.mp m).2).1 eq]; omega
    unfold loss
    omega
  have active_sum : (∑ p ∈ active G, loss G p) = ∑ p ∈ Fives G, loss G p := by
    refine Finset.sum_subset (fun p m =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_active.mp m).1⟩) ?_
    intro p m out
    have five : G.degree p = 5 := (Finset.mem_filter.mp m).2
    exact (short geo five).2.1 (Nat.le_of_not_gt fun k => out (mem_active.mpr ⟨five,k⟩))
  have total := Finset.sum_le_sum per
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,
    Finset.sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_comm _ 4,← active_sum,
    ← Finset.sum_filter_add_sum_filter_not (s := active G) (SeesEight G) (loss G)] at total
  unfold low hotLoss isolated
  rw [add_assoc,add_comm (∑ p ∈ (active G).filter _, loss G p)]
  exact total


end EndCount

end
end FourColor.Augment.Local.Straight.Surround
