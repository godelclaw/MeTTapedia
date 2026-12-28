import MettapediaFourColor.StraightPoleCentreSpill

/-!
# Strict transfer when no pentagon has three large neighbours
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

theorem strict_middle (clean : ¬Spill G) (large : 7 ≤ G.degree a) (ax : G.Adj a x)
    (left : G.Adj x y) (right : G.Adj x z) (ay : G.Adj a y) (az : G.Adj a z)
    (ne : y ≠ z) :
    2 * bill G x + 26 * (flag G y + flag G z) + 2 ≤ 2 * price G x + 52 * flag G x := by
  by_cases high : 7 ≤ G.degree x
  case neg =>
    have other (five : G.degree x = 5) (l : 7 ≤ G.degree y) (r : 7 ≤ G.degree z) : False :=
      clean ⟨x,five,Finset.two_lt_card_iff.mpr ⟨a,y,z,
        Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr ax.symm,large⟩,
        Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr left,l⟩,
        Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr right,r⟩,ay.ne,az.ne,ne⟩⟩
    have no : G.degree x ≠ 5 ∨ G.degree y < 7 ∨ G.degree z < 7 := by
      by_contra! h
      exact other h.1 h.2.1 h.2.2
    simp only [flag,bill,price,station,high,↓reduceIte]
    split_ifs <;> simp only [nominal] <;> omega
  have top : nominal (station G x) = 10 := by
    unfold station
    split_ifs <;> first | rfl | omega
  have u := any_price geo h noTurn x
  have l := one_flank geo h noTurn large ax high left ay
  have r := one_flank geo h noTurn large ax high right az
  have both := wide_price geo h noTurn ax high left right ay az ne
  simp only [price,flag,top,high,↓reduceIte]
  unfold bill at *
  simp only [high,↓reduceIte,shortfall] at *
  split_ifs <;> omega


end Centre

end
end FourColor.Augment.Local.Straight.Surround
