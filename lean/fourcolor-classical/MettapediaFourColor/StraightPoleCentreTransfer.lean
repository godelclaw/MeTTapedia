import MettapediaFourColor.StraightPoleCentrePrice

/-!
# Transfer half the charge at a gap to each adjacent position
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
variable (h : Guards R) (noTurn : ¬SoleTurn G)
include geo h noTurn

theorem two_flanks (large : 7 ≤ G.degree a) (ax : G.Adj a x) (high : 7 ≤ G.degree x)
    (left : G.Adj x y) (right : G.Adj x z) (ay : G.Adj a y) (az : G.Adj a z)
    (ne : y ≠ z) (l : 7 ≤ G.degree y) (r : 7 ≤ G.degree z) :
    250 ≤ valueAt G x := by
  have many : 3 ≤ largeDegree G x :=
    Finset.two_lt_card_iff.mpr ⟨a,y,z,
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr ax.symm,large⟩,
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr left,l⟩,
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr right,r⟩,ay.ne,az.ne,ne⟩
  obtain ⟨_,three,four,five⟩ := link_prices geo h noTurn (Finset.Subset.refl (LargeFaces G)) high
  omega

theorem at_middle (large : 7 ≤ G.degree a) (ax : G.Adj a x)
    (left : G.Adj x y) (right : G.Adj x z) (ay : G.Adj a y) (az : G.Adj a z)
    (ne : y ≠ z) :
    2 * bill G x + 25 * (flag G y + flag G z) ≤ 2 * price G x + 50 * flag G x := by
  by_cases high : 7 ≤ G.degree x
  case neg =>
    simpa only [bill,flag,high,↓reduceIte,mul_zero,zero_add,add_zero] using
      low_price large ax left right ay az
  have top : nominal (station G x) = 10 := by
    unfold station
    split_ifs <;> first | rfl | omega
  have u := sharp_floor geo h noTurn high
  have l := one_flank geo h noTurn large ax high left ay
  have r := one_flank geo h noTurn large ax high right az
  have both := two_flanks geo h noTurn large ax high left right ay az ne
  simp only [bill,price,flag,top,high,↓reduceIte,shortfall]
  split_ifs <;> omega


end Centre

end
end FourColor.Augment.Local.Straight.Surround
