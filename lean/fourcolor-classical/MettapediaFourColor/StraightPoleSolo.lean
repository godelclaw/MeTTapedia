import MettapediaFourColor.StraightPoleBareBudget
import MettapediaFourColor.LocalPortTernarySolo

/-!
# A heptagon with no large neighbour owes no pentagons
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

open Port.Wheel Parallel Ternary Port.Height.Flood

/-- Include an isolated degree-seven vertex with even a single pentagon. -/
theorem single_seven {p v : W} (deg : G.degree v = 7) (lone : ¬Touch G v)
    (e : G.Adj v p) (five : G.degree p = 5) : FitsRim R v := by
  let d : G.Dart := ⟨(v,p),e⟩
  refine ⟨d,2,13,inferInstance,soloSeven,rfl,deg,soloSeven_order,soloSeven_repair,?_⟩
  have sm (i : Index 2) : G.degree (petal R d (-i)) ≤ 6 :=
    le_of_not_gt (fun h => lone ⟨_,petal_adjacent R d _,h⟩)
  intro i
  fin_cases i
  · exact five.le
  all_goals exact sm _

attribute [local instance] Classical.propDecidable

/-- An upper bound for excess in quarter units. -/
def quarterAt (G : SimpleGraph W) [G.LocallyFinite] (v : W) :=
  if G.degree v = 7 ∧ ¬Touch G v then 0
  else 4 * (rim_fives G v).card + 2 * G.degree v / 3 + 24 - 4 * G.degree v

def quarters (G : SimpleGraph W) [Fintype W] [G.LocallyFinite] :=
  ∑ v ∈ LargeFaces G, quarterAt G v

theorem isolated_empty (bad : ∀ x, ¬FitsRim R x)
    {v : W} (eq : G.degree v = 7) (lone : ¬Touch G v) : rim_fives G v = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p h
  obtain ⟨m,d⟩ := Finset.mem_filter.mp h
  exact bad _ (single_seven eq lone ((G.mem_neighborFinset _ _).mp m) d)

theorem quarter_charge (bad : ∀ x, ¬FitsRim R x) (v : W) :
    4 * (rim_fives G v).card + 2 * G.degree v / 3 + 24 ≤ 4 * G.degree v + quarterAt G v := by
  unfold quarterAt
  split
  next h =>
    rw [isolated_empty bad h.1 h.2,Finset.card_empty,h.1]
  omega

end
end FourColor.Augment.Local.Straight.Surround
