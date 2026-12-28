import MettapediaFourColor.StraightPoleTrim

/-!
# Two shared sites make a triple cost at most two full claims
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

/-- A nonbacktracking four-site path of pentagons on a rim. -/
def runFour (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  ∃ x y z w, G.Adj a x ∧ G.Adj a y ∧ G.Adj a z ∧ G.Adj a w ∧
    G.Adj x y ∧ G.Adj y z ∧ G.Adj z w ∧ x ≠ z ∧ y ≠ w ∧
    G.degree x = 5 ∧ G.degree y = 5 ∧ G.degree z = 5 ∧ G.degree w = 5

/-- A shared hexagon next to a rim pentagon matters only if it
sits between two direct claims or near a possible bare arrival. -/
def contested (G : SimpleGraph W) [G.LocallyFinite] (a t : W) :=
  clash G a t ∧
  ((∃ v w, G.Adj a v ∧ G.Adj a w ∧ G.Adj t v ∧ G.Adj t w ∧ v ≠ w ∧
      G.degree v = 5 ∧ G.degree w = 5) ∨
    (∃ p, BareFive G p ∧ (G.Adj t p ∨ ∃ w, G.Adj a w ∧ G.Adj t w ∧ G.Adj w p)))

def clearRim (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  ¬Touch G a ∧ ¬runFour G a ∧ ∀ t, G.Adj a t → ¬contested G a t

variable (h : StripRules R)
include geo h

theorem triple_count {n : ℕ} (d : G.Dart) (num : G.degree d.fst = n + 5)
    (high : 7 ≤ G.degree d.fst) (safe : clearRim G d.fst) :
    (rim_fives G d.fst).card + (singles G d.fst).card ≤
      2 * (Finset.univ.filter (trim fun i : Index n => G.degree (petal R d i) = 5)).card := by
  let z : Index n → W := petal R d
  let f (i) := G.degree (z i) = 5
  let p (i) := privateFive G (z i)
  have pair (i) : Corner R d.fst (z i) (z (i+1)) := hub_corner R d geo.cyclic num i
  have ne (i) : z i ≠ z (i+2) := by
    intro eq
    have v := steps (i+1)
    rw [add_sub_cancel_right,show i+1+1 = i+2 by abel] at v
    exact v (petal_injective R d geo.cyclic num eq)
  have count (g : W → Prop) [DecidablePred g] :
      (Finset.univ.filter fun i => g (z i)).card = ((G.neighborFinset d.fst).filter g).card := by
    have read := sum_petals d num geo.cyclic (fun v => if g v then (1 : ℕ) else 0)
    rw [← Finset.sum_filter,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,smul_eq_mul,
      smul_eq_mul,mul_one,mul_one] at read
    exact read.symm
  unfold singles rim_fives
  rw [← count (fun v => G.degree v = 5),← count (privateFive G)]
  refine trim_count f p (fun _ q => q.1) ?_
  intro i left right
  have r := pair (i+1)
  have v := ne (i+1)
  rw [show i+1+1 = i+2 by abel] at r
  rw [show i+1+2 = i+2+1 by abel] at v
  have low : G.degree (z (i+1)) ≤ 6 := le_of_not_gt fun m => safe.1 ⟨_,r.1,m⟩
  have j := double_claim geo h high (pair i) r (ne i) low (.inl left) right
  have mid : G.degree (z (i+1)) = 5 := by
    have := geo.minimum_degree (z (i+1))
    by_contra v
    exact safe.2.2 _ r.1 ⟨⟨by omega,j,_,r.2.1,(Corner.rotate _ geo.triangular r).1,right⟩,
      .inl ⟨_,_,(pair i).1,r.2.1,(Corner.rotate _ geo.triangular (pair i)).1.symm,
        (Corner.rotate _ geo.triangular r).1,ne i,left,right⟩⟩
  refine ⟨mid,fun m => m.2 j,?_,?_⟩
  · intro l u
    exact (triple_end geo high (pair i) r left mid right j).elim l.2 u.2
  intro next
  exact safe.2.1 ⟨_,_,_,_,(pair i).1,r.1,r.2.1,(pair (i+2)).2.1,
    (Corner.rotate _ geo.triangular (pair i)).1,(Corner.rotate _ geo.triangular r).1,
    (Corner.rotate _ geo.triangular (pair (i+2))).1,ne i,v,left,mid,right,next⟩

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
