import MettapediaFourColor.StraightPoleClusterCredit
import MettapediaFourColor.StraightPoleFiveSpill
import MettapediaFourColor.StraightPoleLinkPrices

/-!
# Degree and triangle bounds at a selected centre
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
open Station EndCount
open scoped Classical
variable {n : ℕ}

open Selection
def ClusterCap (m u : ℕ) (corner : Prop) : Prop :=
  (2 ≤ m → u ≤ 100) ∧ (m = 2 → corner → u ≤ 87) ∧
  (m = 3 → u ≤ 64) ∧ (m = 4 → u ≤ 36) ∧ (5 ≤ m → u = 0)

variable (h : Guards R) (noTurn : ¬SoleTurn G) (quiet : QuietWings G)
include geo h noTurn quiet

theorem credit_links {s : Finset W} (sub : s ⊆ LargeFaces G) (high : 7 ≤ G.degree a) :
    ClusterCap (largeDegree G a) (credit G a) (Linked G s a) := by
  by_cases seven : G.degree a = 7
  case neg =>
    have size := cluster_paid geo h high
    have eight := octagon_credit geo h high
    unfold ClusterCap credit
    unfold credit at eight
    refine ⟨?_,?_,?_,?_,?_⟩ <;> intros <;> omega
  by_cases touch : Touch G a
  case neg =>
    have := mt large_iff.mp touch
    unfold ClusterCap
    refine ⟨?_,?_,?_,?_,?_⟩ <;> intros <;> omega
  obtain ⟨x,e,big⟩ := touch
  obtain ⟨d,hd,last⟩ := expose (n := 2) (R := R) e.symm
  subst a
  let f : Index 2 → ℕ := rowTier R d
  let c (i : Index 2) := tag (station G (places R d i))
  have read (i : Index 2) : degreeTag (c i) = f i := tag_tier _
  have shape : ![degreeTag (c 0),degreeTag (c 1),degreeTag (c 2),degreeTag (c 3),
      degreeTag (c 4),degreeTag (c 5),7] = f := by
    funext i
    fin_cases i <;> try exact read _
    exact ((tier_of (geo.minimum_degree (places R d (6 : Index 2)))).2.2.mpr
      (show 7 ≤ G.degree (petal R d (-Arc.last 2)) by rwa [last])).symm
  have test := fee_test (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)
  dsimp only at test
  rw [shape] at test
  have avoid : ¬quadSeven f := by
    rintro ⟨j,w⟩
    simp only [f,rowTier,(tier_of (geo.minimum_degree _)).1] at w
    exact h.shut (four_window geo d seven j w)
  obtain ⟨two,triple,four,five⟩ := test avoid
  have bd : bill G d.fst ≤ sevenBill f := seven_bound geo h noTurn quiet d seven
  have small : tops f = 2 → sevenBill f ≤ 188 := fun n => (two n).1
  rw [← read_tops geo d (n := 2) seven]
  change ClusterCap (tops f) _ _
  unfold ClusterCap credit
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro hn
    by_cases h2 : tops f = 2
    · have := small h2
      omega
    by_cases h3 : tops f = 3
    · have := triple h3
      omega
    by_cases h4 : tops f = 4
    · have := four h4
      omega
    have := five (by omega)
    omega
  · intro n corner
    rcases (two n).2 (read_linked geo sub d seven corner) with ok|out
    · omega
    exact (h.shut (spill_window geo d seven out)).elim
  · intro n
    have := triple n
    omega
  · intro n
    have := four n
    omega
  intro n
  have := five n
  omega

end Balance

end
end FourColor.Augment.Local.Straight.Surround
