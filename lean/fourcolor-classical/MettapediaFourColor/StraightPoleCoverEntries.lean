import MettapediaFourColor.StraightPoleCoverSum

/-!
# Closed neighbourhoods, vertex counts, and independence counts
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

namespace Balance
open Station
open scoped Classical
variable {n : ℕ}

open Centre (meets)
open EndCount

def sumNear (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  ∑ x ∈ G.neighborFinset a, part G x

theorem plain_entry (s : Finset W) :
    ∑ y, entry G (mass G) s none y = ∑ y ∈ s, part G y := by
  have eq (y : W) : entry G (mass G) s none y = if y ∈ s then part G y else 0 := by
    by_cases h : y ∈ s <;> simp [entry,meets,h,part]
  simp only [eq,← Finset.sum_filter]
  rw [show Finset.univ.filter (fun y => y ∈ s) = s by ext; simp]

theorem centre_entry (s : Finset W) (a : W) :
    ∑ y, entry G (mass G) s (some a) y = mass G a + sumNear G a := by
  have eq (y : W) : entry G (mass G) s (some a) y =
      (if a = y then mass G a else 0) + (if G.Adj a y then part G y else 0) := by
    by_cases same : a = y
    · subst y
      have no : ¬ G.Adj a a := fun e => e.ne rfl
      simp only [entry,meets,true_or,↓reduceIte,no,add_zero]
      omega
    simp [entry,meets,same,part]
  have sub : Finset.univ.filter (G.Adj a) = G.neighborFinset a := by ext; simp
  simp only [eq,Finset.sum_add_distrib,sumNear]
  rw [← Finset.sum_filter (p := G.Adj a),sub]
  simp

variable (h : Guards R) (noTurn : ¬SoleTurn G) (quiet : QuietWings G)
include geo h noTurn quiet

theorem site_sum (s : Finset W) :
    ∑ y ∈ s, part G y ≤ 116 * (s.card : ℤ) := by
  have le (y) (_ : y ∈ s) : part G y ≤ (116 : ℤ) := by
    have := site_cap geo h noTurn quiet y
    unfold Centre.flag at this
    split at this <;> omega
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_comm] using Finset.sum_le_sum le

end Balance

end
end FourColor.Augment.Local.Straight.Surround
