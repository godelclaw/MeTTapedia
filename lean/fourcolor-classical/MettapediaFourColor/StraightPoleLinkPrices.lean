import MettapediaFourColor.StraightPoleThinLinks
import MettapediaFourColor.StraightPolePairValue

/-!
# Lift the local prices to an arbitrary set of large vertices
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

open Selection Fin.NatCast
variable {s : Finset W} (h : Guards R) (noTurn : ¬SoleTurn G)
include geo h noTurn

theorem link_prices (sub : s ⊆ LargeFaces G) (high : 7 ≤ G.degree a) :
    LinkPrices (largeDegree G a) (valueAt G a) (Linked G s a) := by
  have size := value_degree geo h high
  by_cases seven : G.degree a = 7
  case neg => unfold LinkPrices; refine ⟨?_,?_,?_,?_⟩ <;> intros <;> omega
  by_cases touch : Touch G a
  case neg =>
    have := mt large_iff.mp touch
    unfold LinkPrices
    refine ⟨?_,?_,?_,?_⟩ <;> intros <;> omega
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
  have test := seven_prices (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)
  dsimp only at test
  rw [shape] at test
  have bd := sharp_quote geo d seven h noTurn
  have avoid : ¬quadSeven f := by
    rintro ⟨j,w⟩
    simp only [f,rowTier,(tier_of (geo.minimum_degree _)).1] at w
    exact h.shut (four_window geo d seven j w)
  obtain ⟨corner,triple,four,five⟩ := test avoid
  rw [← read_tops geo d (n := 2) seven]
  refine ⟨fun num pair => (corner num (read_linked geo sub d seven pair)).trans bd,
    fun num => (triple num).trans bd,fun num => (four num).trans bd,fun num => (five num).trans bd⟩

end
end FourColor.Augment.Local.Straight.Surround
