import MettapediaFourColor.StraightPoleEndCount

/-!
# Count the unblocked directions around a pentagon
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
def loss (G : SimpleGraph W) [G.LocallyFinite] (p : W) := 4 - castVotes G p

def mark (d : G.Dart) (R : Data G) (i : Index 0) : Bool :=
  decide (G.degree (places R d i) = 5)

def bits (b : Index 0 → Bool) : ℕ := ∑ i, if b i then 1 else 0

def sends (b : Index 0 → Bool) : ℕ :=
  ∑ i, if !b (i+1) && !(b i && b (i+1+1)) then 1 else 0

def beside (b : Index 0 → Bool) := ∃ i, b i = true ∧ b (i+1) = true

instance (b : Index 0 → Bool) : Decidable (beside b) := by unfold beside; infer_instance

/-- At most two marks. Two touching marks shield no additional direction. -/
theorem amounts (b : Index 0 → Bool) :
    (bits b = 0 → sends b = 5) ∧ (bits b ≤ 1 → 4 ≤ sends b) ∧
    (bits b ≤ 2 → 2 ≤ sends b ∧ (beside b → 3 ≤ sends b)) := by
  have check : ∀ a b c d e : Bool, let f : Index 0 → Bool := ![a,b,c,d,e];
      (bits f = 0 → sends f = 5) ∧ (bits f ≤ 1 → 4 ≤ sends f) ∧
      (bits f ≤ 2 → 2 ≤ sends f ∧ (beside f → 3 ≤ sends f)) := by
    decide +kernel
  have eq : b = ![b 0,b 1,b 2,b 3,b 4] := by funext i; fin_cases i <;> rfl
  exact eq.symm ▸ check (b 0) (b 1) (b 2) (b 3) (b 4)

include geo in
theorem read_marks (d : G.Dart) (num : G.degree d.fst = 0+5) :
    bits (mark d R) = (atFives G d.fst).card ∧ sends (mark d R) = castVotes G d.fst := by
  constructor
  · rw [← branch_number geo d num]
    unfold bits countFives
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mark, decide_eq_true_eq,rowTier, (tier_of (geo.minimum_degree (places R d i))).1]
  unfold sends castVotes
  rw [around_sum d num geo.cyclic (vote G d.fst)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : commonTier G (places R d (i+1)) d.fst 5 =
      commonTier G d.fst (places R d (i+1)) 5 := by
    unfold commonTier
    rw [Finset.inter_comm]
  rw [vote,e,two_common geo d num i 5]
  simp only [num,mark,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
    Bool.and_eq_false_eq_eq_false_or_eq_false,(tier_of (geo.minimum_degree (places R d i))).1,
    (tier_of (geo.minimum_degree (places R d (i+1+1)))).1]
  by_cases a : G.degree (places R d i) = 5 <;>
    by_cases b : G.degree (places R d (i+1)) = 5 <;>
    by_cases c : G.degree (places R d (i+1+1)) = 5 <;> simp [a,b,c]

end EndCount

end
end FourColor.Augment.Local.Straight.Surround
