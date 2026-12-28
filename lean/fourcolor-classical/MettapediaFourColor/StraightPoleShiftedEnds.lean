import MettapediaFourColor.StraightPoleEndDemand
import MettapediaFourColor.StraightPoleTrimPayment

/-!
# Counting all the ends by a shifted selection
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

/-- An end is any claim other than the middle of a triple.
A triple consumes the middle on the left and the first on the right. -/
theorem shifted_ends (f e : Index n → Prop) [DecidablePred f] [DecidablePred e]
    (sub : ∀ i, e i → f i)
    (link : ∀ i, f i → f (i+2) → f (i+1) ∧ ¬e (i+1)) :
    (Finset.univ.filter e).card ≤ (Finset.univ.filter (trim f)).card := by
  let val (g : Index n → Prop) [DecidablePred g] (i : Index n) : ℕ := if g i then 1 else 0
  have cmp (i : Index n) : val e (i+1) + val f i ≤ val (trim f) i + val f (i+1) := by
    have le : val e (i+1) ≤ val f (i+1) := by
      by_cases endp : e (i+1)
      · simp [val,endp,sub _ endp]
      simp [val,endp]
    by_cases q : f i
    · by_cases s : f (i+2)
      · obtain ⟨mid,no⟩ := link i q s
        simp [val,no,q,mid,trim,s]
      have hit : trim f i := ⟨q,s⟩
      have eq : val f i = val (trim f) i := by simp [val,hit,q]
      omega
    have zero : val f i = 0 := by simp [val,q]
    omega
  have sum := Finset.sum_le_sum (s := Finset.univ) fun i _ => cmp i
  have rot (g : Index n → Prop) [DecidablePred g] : (∑ i, val g (i+1)) = ∑ i, val g i :=
    Equiv.sum_comp (Equiv.addRight (1 : Index n)) (val g)
  have read (g : Index n → Prop) [DecidablePred g] :
      (∑ i, val g i) = (Finset.univ.filter g).card := by
    unfold val
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,rot,rot,read e,read (trim f)] at sum
  omega

variable (h : StripRules R)
include geo h

theorem end_count (d : G.Dart) (num : G.degree d.fst = n + 5)
    (high : 7 ≤ G.degree d.fst) (safe : quietRim G d.fst) :
    (endsAt G d.fst).card ≤
      (Finset.univ.filter (trim fun i : Index n => G.degree (petal R d i) = 5)).card := by
  let z : Index n → W := petal R d
  let e (v) := G.degree v = 5 ∧ ¬interiorAt G d.fst v
  have count : (endsAt G d.fst).card = (Finset.univ.filter fun i => e (z i)).card := by
    have read := sum_petals d num geo.cyclic (fun v => if e v then (1 : ℕ) else 0)
    rw [← Finset.sum_filter,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,smul_eq_mul,
      smul_eq_mul,mul_one,mul_one] at read
    rw [endsAt,rim_fives,Finset.filter_filter]
    exact read
  rw [count]
  refine shifted_ends _ _ (fun _ q => q.1) ?_
  intro i left right
  have pair (i) : Corner R d.fst (z i) (z (i+1)) := hub_corner R d geo.cyclic num i
  have ne : z i ≠ z (i+2) := by
    intro eq
    have v := steps (i+1)
    rw [add_sub_cancel_right,show i+1+1 = i+2 by abel] at v
    exact v (petal_injective R d geo.cyclic num eq)
  have r := pair (i+1)
  rw [show i+1+1 = i+2 by abel] at r
  have back := (Corner.rotate _ geo.triangular (pair i)).1.symm
  have fore := (Corner.rotate _ geo.triangular r).1
  have inside : interiorAt G d.fst (z (i+1)) :=
    ⟨_,_,ne,(pair i).1,r.2.1,back,fore,left,right⟩
  refine ⟨?_,fun m => m.2 inside⟩
  have low : G.degree (z (i+1)) ≤ 6 := le_of_not_gt fun m => safe.1 ⟨_,r.1,m⟩
  have j := h.guard high (pair i).1 r.1 r.2.1 back fore ne left low right
  have := geo.minimum_degree (z (i+1))
  change G.degree (z (i+1)) = 5
  by_contra v
  exact safe.2 _ r.1 ⟨⟨by omega,j,_,r.2.1,fore,right⟩,
    .inl ⟨_,_,(pair i).1,r.2.1,back,fore,ne,left,right⟩⟩

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
