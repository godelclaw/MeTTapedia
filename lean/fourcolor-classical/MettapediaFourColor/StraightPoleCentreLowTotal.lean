import MettapediaFourColor.StraightPoleCentreLow

/-!
# A small centre can exhaust its allowance only with five large neighbours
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

theorem low_total (low : G.degree a ≤ 6) :
    neighbourBill G a ≤ 300 ∧ (300 ≤ neighbourBill G a → G.degree a = 5 ∧
      5 ≤ largeDegree G a) := by
  have cmp (x y z) (ax : G.Adj a x) (xy : G.Adj x y) (xz : G.Adj x z) :=
    low_middle geo h noTurn ax xy xz
  by_cases five : G.degree a = 5
  · have total := rim_total (a := a) geo 15 30 60
      (fun x y z ax xy xz ay az ne => (cmp x y z ax xy xz ay az ne).1 five)
    have small : largeDegree G a ≤ G.degree a :=
      (Finset.card_filter_le _ _).trans_eq (G.card_neighborFinset_eq_degree a)
    omega
  have mn := geo.minimum_degree a
  have six : G.degree a = 6 := by omega
  have total := rim_total (a := a) geo 25 50 49
    (fun x y z ax xy xz ay az ne => (cmp x y z ax xy xz ay az ne).2 six)
  by_cases pos : 0 < largeDegree G a
  · omega
  have none : neighbourBill G a = 0 := by
    refine Finset.sum_eq_zero fun x m => ?_
    have miss : ¬7 ≤ G.degree x :=
      fun hi => pos (large_iff.mpr ⟨x,(G.mem_neighborFinset _ _).mp m,hi⟩)
    simp [bill,miss]
  omega


end Centre

end
end FourColor.Augment.Local.Straight.Surround
