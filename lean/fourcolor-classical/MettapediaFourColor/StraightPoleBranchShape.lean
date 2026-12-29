import MettapediaFourColor.StraightPoleBranchTest
import MettapediaFourColor.StraightPoleLowRules
import MettapediaFourColor.StraightPoleStagger

/-!
# Detect a branch from ordinary adjacency and degree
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

def atFives (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  (G.neighborFinset p).filter fun x => G.degree x = 5

omit [Fintype W] in
theorem mem_atFives : x ∈ atFives G p ↔ G.Adj p x ∧ G.degree x = 5 := by
  simp [atFives]

include geo in
theorem branch_number (d : G.Dart) (num : G.degree d.fst = 0 + 5) :
    countFives (rowTier R d) = (atFives G d.fst).card := by
  let c (v) : ℕ := if G.degree v = 5 then 1 else 0
  have eq : (atFives G d.fst).card = ∑ v ∈ G.neighborFinset d.fst, c v := by
    unfold c atFives
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [eq, around_sum d num geo.cyclic]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (1 : Index 0)) (fun i => c (places R d i))).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [rowTier, (tier_of (geo.minimum_degree (places R d i))).1, c]

def PentagonBranch (R : Data G) (p : W) :=
  ∃ d : G.Dart, d.fst = p ∧ ∀ i, rowTier R d i = branchTag i

include geo in
theorem FiveChecks.branch_shape (h : FiveChecks R) (five : G.degree p = 5)
    (many : 3 ≤ (atFives G p).card) :
    (atFives G p).card = 3 ∧ PentagonBranch R p := by
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := p)).mp (by omega)
  let d : G.Dart := ⟨(p,x),e⟩
  have num : G.degree d.fst = 0 + 5 := five
  let f : Index 0 → ℕ := rowTier R d
  let c (i : Index 0) := tag (station G (places R d i))
  have read (i : Index 0) : (c i).val + 5 = f i := tag_tier _
  have shape : ![(c 0).val + 5, (c 1).val + 5, (c 2).val + 5, (c 3).val + 5,
      (c 4).val + 5] = f := by
    funext i
    fin_cases i <;> exact read _
  have test := branch_test (c 0) (c 1) (c 2) (c 3) (c 4)
  dsimp only at test
  rw [shape] at test
  have eq : countFives f = (atFives G p).card := branch_number geo d num
  obtain ⟨cost,j,hit⟩ := test (FiveChecks.small_rules geo h d num (by omega)) (by omega)
  refine ⟨eq.symm.trans cost, WheelNeighborhood.around R d (-j).val,
    WheelNeighborhood.around_fst R d _, ?_⟩
  intro i
  unfold rowTier places
  rw [petal_turn geo d num (-j) (-i), show -j + -i = -(j + i) by abel]
  exact hit i

include geo in
theorem branch_shape (h : Guards R) (five : G.degree p = 5)
    (many : 3 ≤ (atFives G p).card) :
    (atFives G p).card = 3 ∧ PentagonBranch R p :=
  FiveChecks.branch_shape geo (h.checks geo) five many

end
end FourColor.Augment.Local.Straight.Surround
