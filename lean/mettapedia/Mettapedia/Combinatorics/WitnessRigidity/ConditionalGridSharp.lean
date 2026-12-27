import Mettapedia.Combinatorics.WitnessRigidity.ConditionalGridIntegral

/-!
# Realizing all five threshold spectra already on a three-by-three grid
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ConditionalGrid
open Finset JointTest ThreePoint
open scoped Classical

variable {X : Type*} [Lattice X]
variable {f g : X → ℝ} {x y : X}

noncomputable section

abbrev Cell := Fin 3 × Fin 3

def allRates (p : Cell) : ℤ := if p.1 = 0 then 1 else -1
def noRates (p : Cell) : ℤ := if p = (2,2) then 1 else 0
def highRates (p : Cell) : ℤ := if p = (1,0) then 1 else if p.1 = 2 ∧ p.2 ≠ 0 then -1 else 0
def lowRates (p : Cell) : ℤ := if p = (1,2) then -1 else if p = (2,0) then 1 else 0
def onlyHalf (p : Cell) : ℤ :=
  if p = (1,0) then 1 else if p = (0,2) ∨ (p.1 = 2 ∧ p.2 ≠ 0) then -1 else 0

def accepts (w : Cell → ℤ) (a : ℝ) :=
  SortedBudget.Fits SortedBudget.Chain (cost (yes w) (active w) a)

variable {a : ℝ}

theorem classify (w : Cell → ℤ) (ha : Interior a) :
    accepts w a ↔ Good w ∧ (Has w 1 → 1 ≤ 2*a) ∧ (Has w (-1) → 2*a ≤ 1) :=
  pair_iff.trans (integer_test _ ha)

theorem all (ha : Interior a) : accepts allRates a := by
  rw [classify _ ha]
  exact ⟨by decide,fun h => absurd h (by decide),fun h => absurd h (by decide)⟩

theorem none (ha : Interior a) : ¬ accepts noRates a := by
  rw [classify _ ha]
  exact fun h => absurd h.1 (by decide)

theorem high (ha : Interior a) : accepts highRates a ↔ 1/2 ≤ a := by
  rw [classify _ ha]
  constructor
  · exact fun h => by linarith [h.2.1 (by decide)]
  · exact fun h => ⟨by decide,fun _ => by linarith,fun h => absurd h (by decide)⟩

theorem low (ha : Interior a) : accepts lowRates a ↔ a ≤ 1/2 := by
  rw [classify _ ha]
  constructor
  · exact fun h => by linarith [h.2.2 (by decide)]
  · exact fun h => ⟨by decide,fun h => absurd h (by decide),fun _ => by linarith⟩

theorem singleton (ha : Interior a) : accepts onlyHalf a ↔ a = 1/2 := by
  rw [classify _ ha]
  constructor
  · exact fun h => by linarith [h.2.1 (by decide),h.2.2 (by decide)]
  · exact fun h => ⟨by decide,fun _ => by linarith,fun _ => by linarith⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ConditionalGrid
