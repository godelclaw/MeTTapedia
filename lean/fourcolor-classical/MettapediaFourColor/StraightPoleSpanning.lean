import MettapediaFourColor.StraightPolePrice

/-!
# A single spanning subgraph pays for all recursive choices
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

variable {c d u : W}

/-- A spanning witness retains only the edges used for the count. -/
def RegularSpanning (G : SimpleGraph W) [G.LocallyFinite] (d : ℕ) :=
  ∃ A : SimpleGraph W, A ≤ G ∧ ∀ x ∈ LargeFaces G, (links A (LargeFaces G) x).card = d

theorem regular_price (d n : ℕ) (rate : d = 2 ∨ d = 3 ∨ d = 4) (order : n ≤ d+5) :
    n * allowanceAt d + (6*d - allowanceAt d) * (n-6) < 120 := by
  rcases rate with rfl|rfl|rfl
  · change n * 17 + 0 * (n-6) < 120
    omega
  · change n * 12 + 6 * (n-6) < 120
    omega
  change n * 6 + 18 * (n-6) < 120
  omega

theorem regular_budget {d : ℕ} (rate : d = 2 ∨ d = 3 ∨ d = 4)
    (few : (LargeFaces G).card ≤ d+5) (graph : RegularSpanning G d) :
    WithinBudget G := by
  obtain ⟨A,sub,degree⟩ := graph
  apply budget_in_graph A sub (6*d - allowanceAt d)
  · intro x hx
    rw [degree x hx]
    omega
  have eq : bill A (LargeFaces G) = (LargeFaces G).card * allowanceAt d := by
    calc
      _ = ∑ _v ∈ LargeFaces G, allowanceAt d :=
        Finset.sum_congr rfl fun v m => congrArg allowanceAt (degree v m)
      _ = _ := by rw [Finset.sum_const,smul_eq_mul]
  rw [eq]
  exact regular_price _ _ rate few

end
end FourColor.Augment.Local.Straight.Surround
