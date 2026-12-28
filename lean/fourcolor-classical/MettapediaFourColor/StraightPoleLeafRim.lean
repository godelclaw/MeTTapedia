import MettapediaFourColor.StraightPoleLeafSite
import MettapediaFourColor.StraightPoleWingGain
import MettapediaFourColor.StraightPoleCrowdedWindow

/-!
# No heptagon collects more than thirty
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

open Port.Dual.Moment Fin.NatCast

open EndCount

namespace LeafPay

variable (d : G.Dart) (num : G.degree d.fst = 2 + 5)
local notation "P" => (fun i : Index 2 => places R d i)
local notation "M" => (fun i : Index 2 => tag G (P i))

include geo num in
omit [Fintype W] in
theorem rim_site [Finite W] (quiet : QuietWings G) (i : Index 2) :
    pay G (P (i+1)) d.fst ≤ atSite M i := by
  let _ := Fintype.ofFinite W
  have adj (j : Index 2) : G.Adj d.fst (P j) := petal_adjacent R d _
  have con (j : Index 2) : G.Adj (P j) (P (j+1)) := places_adj geo d num j
  have back (j : Index 2) : G.Adj (P j) (P (j-1)) := by
    simpa only [sub_add_cancel] using (con (j-1)).symm
  have ne : P (i+1) ≠ P (i-1) := by
    simpa only [sub_add_cancel] using (places_ne geo d num (i-1)).symm
  exact rim_price geo quiet num (adj _) ⟨adj i,(con i).symm,adj _,back i,ne⟩
    (adj _) (back _) ⟨adj _,con _,adj _,con _,places_ne geo d num (i+1)⟩
    (adj _) (con _) (places_ne geo d num i)

include geo num in
theorem no_four (h : Guards R) : limited M := by
  intro i
  by_contra! e
  obtain ⟨h1,h2,h3,h4⟩ := e
  apply h.shut
  apply four_window geo d num i
  intro j hj jk
  have pos : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
    fin_cases j <;> first | decide | contradiction
  rcases pos with rfl|rfl|rfl|rfl
  · exact nonzero.mp h1
  · rw [show i+2 = i+1+1 by fin_cases i <;> rfl]; exact nonzero.mp h2
  · rw [show i+3 = i+1+1+1 by fin_cases i <;> rfl]; exact nonzero.mp h3
  · rw [show i+4 = i+1+1+1+1 by fin_cases i <;> rfl]; exact nonzero.mp h4

include geo in
theorem collected (h : Guards R) (quiet : QuietWings G) (da : G.degree a = 7) :
    ∑ p ∈ G.neighborFinset a, pay G p a ≤ 30 := by
  obtain ⟨x,ax⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp (by omega)
  let e : G.Dart := ⟨(a,x),ax⟩
  have deg : G.degree e.fst = 2 + 5 := da
  rw [around_sum e deg geo.cyclic (fun y => pay G y a)]
  exact le_trans (Finset.sum_le_sum (fun i _ => rim_site geo e deg quiet i))
    (capacity_seven _ (no_four geo e deg h))

end LeafPay

end
end FourColor.Augment.Local.Straight.Surround
