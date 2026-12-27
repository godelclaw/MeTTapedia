import Mettapedia.Combinatorics.WitnessRigidity.CoverChoicePrices
import Mettapedia.Combinatorics.WitnessRigidity.PeelSpectrum
import Mettapedia.Combinatorics.WitnessRigidity.SpokeFitExact

/-!
# Petersen read costs with ordered prices

The response protocol may depend on the menu and the pricing. Each
unknown input consists of active pairs of a continuation and a price
threshold. All monotone questions about these inputs are allowed.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CoverChoice
open Finset Priced RoundCapacity
open scoped Classical

variable {X Y V W P : Type*} {n m k : ℕ} {s d t : Finset W}

open Petersen

def Handles (R : W → X → Prop) (t : Finset W) (levels rounds reads : ℕ) :=
  ∀ (p : W → Fin levels), ∀ s ⊆ t, Selects (affordable R (fixed p)) s
    MonotoneBit Set.Finite (fun b => b.length ≤ rounds ∧ b.sum ≤ reads)

theorem handles_iff {R : W → X → Prop} {levels r : ℕ} (hr : 0 < r)
    (bound : ∀ p : W → Fin levels, width R (fixed p) t ≤ n)
    (sharp : ∃ p : W → Fin levels, width R (fixed p) t = n) (k : ℕ) :
    Handles R t levels r k ↔ n < optimum r k := by
  constructor
  · intro h
    obtain ⟨p, eq⟩ := sharp
    rw [← eq]
    exact (rounds_iff _ _ _ hr k).mp (h p)
  · intro h p
    exact (rounds_iff _ _ _ hr k).mpr ((bound p).trans_lt h)

/-- The original 243 possible assignments on each side, including
assignments which never occur in a proper colouring. -/
theorem petersen [NeZero m] {r : ℕ} (hr : 0 < r) (k : ℕ) :
    Handles Proper univ m r k ↔ PeelTable.Spokes.spectrum m < optimum r k :=
  handles_iff hr PeelTable.Spokes.optimum.1 PeelTable.Spokes.optimum.2 k

/-- Only cycle colourings are indexed in this repeated table. -/
theorem repeated (d : ℕ) {r : ℕ} (hr : 0 < r) (k : ℕ) :
    Handles (SpokeFit.spoke d) univ (d*4+1) r k ↔ 21 ^ d < optimum r k :=
  handles_iff hr SpokeFit.repeated_bound (SpokeFit.repeated_optimal d) k

/-- Two-round minima across successive price levels. -/
def twoCost : ℕ → ℕ
  | 0 => 0
  | 1 => 6
  | 2 => 7
  | _+3 => 8

theorem two_threshold [NeZero m] :
    Handles Proper univ m 2 (twoCost m) ∧ ¬Handles Proper univ m 2 (twoCost m - 1) := by
  rw [petersen (by decide), petersen (by decide)]
  match m, NeZero.ne m with
  | 0, ne => exact (ne rfl).elim
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | 4, _ => decide
  | n+5, _ => exact (by decide : 21 < optimum 2 8 ∧ ¬21 < optimum 2 7)

end Mettapedia.Combinatorics.WitnessRigidity.CoverChoice
