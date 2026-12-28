import MettapediaFourColor.StraightPolePentagonCount

/-!
# Deleting leaves removes all branching away from degrees above seven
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

open scoped Classical

variable (s : Finset W)

omit [Fintype W] in
theorem inFive_total (h : Pruned G) (five : ∀ p ∈ s, G.degree p = 5) :
    (∑ p ∈ s, (inFive G s p).card) ≤
      2 * s.card + (s.filter fun p => SeesEight G p).card := by
  have count := inFive_branches s h five
  have step : ∀ x ∈ s,
      (inFive G s x).card + (if (inFive G s x).card ≤ 1 then 1 else 0) ≤
      2 + (if SeesEight G x then 1 else 0) +
        (if 3 ≤ (inFive G s x).card ∧ ¬ SeesEight G x then 1 else 0) := by
    intro x xs
    have bd : (inFive G s x).card ≤ 3 := by
      by_cases many : 3 ≤ (inFive G s x).card
      · exact (inFive_branch s h five xs many).1.le
      omega
    split_ifs <;> try omega
    rename_i _ low no
    have : ¬3 ≤ (inFive G s x).card := fun many => no ⟨many, low⟩
    omega
  have total := Finset.sum_le_sum step
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
    smul_eq_mul, mul_one, mul_comm _ 2] at total
  omega

omit [Fintype W] in
theorem inFive_core (h : Pruned G) (five : ∀ p ∈ s, G.degree p = 5)
    (continued : ∀ y ∈ s, 2 ≤ (atFives G y).card) {p : W} (mem : p ∈ s)
    (low : ¬SeesEight G p) : (inFive G s p).card ≤ 2 := by
  by_contra! many
  obtain ⟨y,ys,leaf⟩ := (inFive_branch s h five mem many).2.resolve_left low
  have := continued y ys
  rw [leaf, Finset.card_singleton] at this
  omega

end
end FourColor.Augment.Local.Straight.Surround
