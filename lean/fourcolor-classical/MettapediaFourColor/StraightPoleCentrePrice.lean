import MettapediaFourColor.StraightPoleEndRemaining

/-!
# A large vertex can pay for the large neighbours around it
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
open scoped Classical
open Selection

def bill (G : SimpleGraph W) [G.LocallyFinite] (x : W) : ℤ :=
  if 7 ≤ G.degree x then (shortfall G x : ℤ) else 0

def flag (G : SimpleGraph W) [G.LocallyFinite] (x : W) : ℤ :=
  if 7 ≤ G.degree x then 1 else 0

def price (G : SimpleGraph W) [G.LocallyFinite] (x : W) :=
  20 * (1 + flag G x) + nominal (station G x)

omit [Fintype W] in
theorem low_price (large : 7 ≤ G.degree a) (ax : G.Adj a x)
    (left : G.Adj x y) (right : G.Adj x z) (ay : G.Adj a y) (az : G.Adj a z) :
    25 * (flag G y + flag G z) ≤ 2 * price G x := by
  have enough (cost : 5 ≤ nominal (station G x)) :
      25 * (flag G y + flag G z) ≤ 2 * price G x := by
    unfold price flag
    split_ifs <;> omega
  by_cases touch : 7 ≤ G.degree y ∨ 7 ≤ G.degree z
  · have j : JointAt G x := by
      rcases touch with h|h
      · exact ⟨a,y,ay.ne,ax.symm,large,left,h⟩
      exact ⟨a,z,az.ne,ax.symm,large,right,h⟩
    apply enough
    unfold station
    simp only [j,not_true_eq_false,and_false,↓reduceIte]
    split_ifs <;> decide
  push Not at touch
  have cost : 0 ≤ nominal (station G x) := by unfold station; split_ifs <;> decide
  unfold price flag
  split_ifs <;> omega

variable (h : Guards R) (noTurn : ¬SoleTurn G)

include geo h noTurn in
theorem one_flank (large : 7 ≤ G.degree a) (ax : G.Adj a x) (high : 7 ≤ G.degree x)
    (left : G.Adj x y) (ay : G.Adj a y) (big : 7 ≤ G.degree y) :
    240 ≤ valueAt G x := by
  have corner : Linked G (LargeFaces G) x := by
    exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,large⟩,ax.symm⟩,
      y,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,big⟩,left⟩,ay⟩
  have many : 2 ≤ largeDegree G x :=
    Finset.one_lt_card_iff.mpr ⟨a,y,
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr ax.symm,large⟩,
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr left,big⟩,ay.ne⟩
  obtain ⟨two,three,four,five⟩ := link_prices geo h noTurn (Finset.Subset.refl (LargeFaces G)) high
  by_cases e : largeDegree G x = 2
  · exact two e corner
  omega


end Centre

end
end FourColor.Augment.Local.Straight.Surround
