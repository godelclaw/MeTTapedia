import MettapediaFourColor.StraightPoleDomino

/-!
# An even upper bound on the claims at a rim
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

variable {n : ℕ}

theorem domino_count (f u e : Index n → Prop) [DecidablePred f] [DecidablePred u]
    [DecidablePred e] (sub : ∀ i, u i → f i)
    (pairs : ∀ i, e i → f i ∧ f (i+1) ∧ ¬u i ∧ ¬u (i+1) ∧ ¬e (i+1))
    (hit : ∀ i, f i → f (i+2) → e i ∨ e (i+1)) :
    ∃ w : ℕ, (Finset.univ.filter f).card + (Finset.univ.filter u).card ≤ 2*w ∧
      2*w ≤ (Finset.univ.filter f).card + (Finset.univ.filter (trim f)).card := by
  let val (g : Index n → Prop) [DecidablePred g] (i : Index n) : ℕ := if g i then 1 else 0
  have cmp (i : Index n) :
      val e i + val e (i+1) + val u (i+1) ≤ val f (i+1) := by
    by_cases first : e i
    · obtain ⟨_,q,_,r,s⟩ := pairs i first
      simp [val,first,q,r,s]
    by_cases second : e (i+1)
    · obtain ⟨q,_,r,_⟩ := pairs _ second
      simp [val,first,second,q,r]
    by_cases k : u (i+1)
    · simp [val,first,second,k,sub _ k]
    simp [val,first,second,k]
  have pay (i : Index n) : val f i ≤ val (trim f) i + val e i + val e (i+1) := by
    by_cases l : f i
    · by_cases r : f (i+2)
      · rcases hit i l r with p | p <;> simp [val,l,p,trim,r]
      simp [val,trim,l,r]
      omega
    simp [val,l]
  have rot (g : Index n → Prop) [DecidablePred g] (k : Index n) :
      (∑ i, val g (i+k)) = ∑ i, val g i := Equiv.sum_comp (Equiv.addRight k) (val g)
  have read (g : Index n → Prop) [DecidablePred g] :
      (∑ i, val g i) = (Finset.univ.filter g).card := by
    unfold val
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  have c := Finset.sum_le_sum (s := Finset.univ) fun i _ => cmp i
  have p := Finset.sum_le_sum (s := Finset.univ) fun i _ => pay i
  simp only [Finset.sum_add_distrib,rot,read] at c p
  refine ⟨(Finset.univ.filter f).card - (Finset.univ.filter e).card,?_⟩
  omega

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
