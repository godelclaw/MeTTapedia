import MettapediaFourColor.StraightPoleTrimmedGain

/-!
# Interior and end incidences on a large rim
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

/-- Both flanks of the edge ap are pentagons. -/
def interiorAt (G : SimpleGraph W) [G.LocallyFinite] (a p : W) :=
  ∃ x y, x ≠ y ∧ G.Adj a x ∧ G.Adj a y ∧ G.Adj p x ∧ G.Adj p y ∧
    G.degree x = 5 ∧ G.degree y = 5

def buried (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  ∃ a b, a ≠ b ∧ G.Adj a p ∧ G.Adj b p ∧ 7 ≤ G.degree a ∧ 7 ≤ G.degree b ∧
    interiorAt G a p ∧ interiorAt G b p

def shortPole (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  G.degree a ≤ 8 ∧ ¬Touch G a

def endsAt (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  (rim_fives G a).filter (fun p => ¬interiorAt G a p)

def endPay (G : SimpleGraph W) [G.LocallyFinite] (p a : W) : ℕ :=
  if shortPole G a then pay G p a else
    (if G.Adj a p ∧ ¬interiorAt G a p then 6 else 0) +
    (if ¬Touch G p ∧ Via G p a then 2 else 0)

def endBill (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  if shortPole G a then units G a else 6 * (endsAt G a).card + 2 * arrivals G a

theorem read_endBill (a : W) : (∑ p ∈ Fives G, endPay G p a) = endBill G a := by
  by_cases small : shortPole G a
  · simp only [endBill,endPay,small,ite_true,read_units]
  have one : (Fives G).filter (fun p => G.Adj a p ∧ ¬interiorAt G a p) = endsAt G a := by
    ext x; simp [Fives,rim_fives,endsAt]; tauto
  have two : (Fives G).filter (fun p => ¬Touch G p ∧ Via G p a) =
      (holes G).filter (fun p => Via G p a) := by
    rw [holes,Finset.filter_filter]
  unfold endPay endBill arrivals
  simp only [small,ite_false,Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.sum_const,smul_eq_mul,one,two]
  omega

omit [Fintype W] in
theorem pay_end (adj : G.Adj a p) (e : ¬interiorAt G a p)
    (ok : ¬shortPole G a ∨ privateFive G p) : 6 ≤ endPay G p a := by
  by_cases s : shortPole G a
  · rw [endPay,ite_eq_left s,pay,ite_eq_left adj,
      ite_eq_left (And.intro adj (ok.resolve_left (not_not.mpr s)))]
    omega
  rw [endPay,ite_eq_right s,ite_eq_left (And.intro adj e)]
  omega

omit [Fintype W] in
theorem half_end (adj : G.Adj a p) (e : ¬interiorAt G a p) : 3 ≤ endPay G p a := by
  unfold endPay pay
  rw [ite_eq_left adj,ite_eq_left (And.intro adj e)]
  split <;> omega

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
