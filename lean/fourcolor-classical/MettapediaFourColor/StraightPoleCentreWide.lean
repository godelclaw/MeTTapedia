import MettapediaFourColor.StraightPoleCentreBonus

/-!
# Uniform price for a large vertex between two large flanks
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

namespace Centre
variable (h : Guards R) (noTurn : ¬SoleTurn G)
include geo h noTurn

theorem wide_price (ax : G.Adj a x) (high : 7 ≤ G.degree x)
    (left : G.Adj x y) (right : G.Adj x z) (ay : G.Adj a y) (az : G.Adj a z)
    (ne : y ≠ z) (l : 7 ≤ G.degree y) (r : 7 ≤ G.degree z) :
    bill G x ≤ if G.degree a = 5 then 60 else 49 := by
  let d : G.Dart := ⟨(x,a),ax.symm⟩
  have flank {n : ℕ} (num : G.degree x = n + 5) :=
    high_both geo d num left right ay az ne l r
  rw [bill,ite_eq_left high,shortfall]
  by_cases seven : G.degree x = 7
  · obtain ⟨s,t⟩ := flank (n := 2) seven
    have test : (if G.degree a = 5 then 240 else 251) ≤ valueAt G x :=
      seven_flanks geo h noTurn d seven s t
    split_ifs at * <;> omega
  have many : 2 ≤ largeDegree G x :=
    Finset.one_lt_card_iff.mpr ⟨y,z,
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr left,l⟩,
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr right,r⟩,ne⟩
  have base := value_degree geo h high
  have minimum := geo.minimum_degree a
  by_cases big : 7 ≤ G.degree a
  · have more : 3 ≤ largeDegree G x :=
      Finset.two_lt_card_iff.mpr ⟨a,y,z,
        Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr ax.symm,big⟩,
        Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr left,l⟩,
        Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr right,r⟩,ay.ne,az.ne,ne⟩
    split_ifs <;> omega
  by_cases eight : G.degree x = 8
  case neg => split_ifs <;> omega
  split_ifs
  · omega
  obtain ⟨s,t⟩ := flank (n := 3) eight
  have six : G.degree a = 6 := by omega
  have strong : 252 ≤ valueAt G x := eight_flanks geo h d eight six s t many
  omega

theorem any_price (x : W) : bill G x ≤ 75 := by
  by_cases high : 7 ≤ G.degree x
  · have := sharp_floor geo h noTurn high
    rw [bill,ite_eq_left high,shortfall]
    omega
  simp [bill,high]


end Centre

end
end FourColor.Augment.Local.Straight.Surround
