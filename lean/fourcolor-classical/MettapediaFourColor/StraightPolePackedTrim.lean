import MettapediaFourColor.StraightPoleEvenClaims

/-!
# Packing both bare arrivals and terminal claims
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

open Port.Dual.Moment Fin.NatCast

namespace Incidence

theorem packed_trim {n : ℕ} (f b : Index n → Prop) [DecidablePred f] [DecidablePred b]
    (space : ClearsFive f b) :
    (Finset.univ.filter f).card + (Finset.univ.filter (trim f)).card +
      2 * (Finset.univ.filter b).card ≤ n + 5 := by
  let val (g : Index n → Prop) [DecidablePred g] (i : Index n) : ℕ := if g i then 1 else 0
  have cmp (i : Index n) :
      val f (i+2) + val (trim f) i + val b (i+1) + val b (i+2) ≤ 1 := by
    by_cases v : b (i+1)
    · obtain ⟨_,x,_,y,_,z⟩ := space _ v
      rw [add_sub_cancel_right] at x
      rw [show i+1+1 = i+2 by abel] at y z
      simp [val,x,y,z,v,trim]
    by_cases w : b (i+2)
    · obtain ⟨x,_,y,_⟩ := space _ w
      rw [add_sub_cancel_right] at x
      simp [val,v,w,x,y,trim]
    by_cases m : f (i+2)
    · simp [val,v,w,m,trim]
    simp only [val,v,w,m,ite_false]
    split <;> decide
  have rot (g : Index n → Prop) [DecidablePred g] (k : Index n) :
      (∑ i, val g (i+k)) = ∑ i, val g i := Equiv.sum_comp (Equiv.addRight k) (val g)
  have read (g : Index n → Prop) [DecidablePred g] :
      (∑ i, val g i) = (Finset.univ.filter g).card := by
    unfold val
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  have sum := Finset.sum_le_sum (s := Finset.univ) fun i _ => cmp i
  simp only [Finset.sum_add_distrib,rot,read,Finset.sum_const,smul_eq_mul,
    Finset.card_univ,Fintype.card_fin] at sum
  omega

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
