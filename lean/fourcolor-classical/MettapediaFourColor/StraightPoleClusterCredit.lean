import MettapediaFourColor.StraightPoleFeeReserve
import MettapediaFourColor.StraightPoleTenLarge

/-!
# Net credit after curvature, including the strict octagon case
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

def credit (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  (bill G a + 88 * (6 - (G.degree a : ℤ))).toNat

variable (h : Guards R) (high : 7 ≤ G.degree a)
include geo h high

theorem credit_cap (noTurn : ¬SoleTurn G) (quiet : QuietWings G) : credit G a ≤ 116 := by
  have := upper geo h noTurn quiet high
  unfold credit
  omega

theorem rim_paid (d : G.Dart) (num : G.degree d.fst = n + 5) (eq : a = d.fst) :
    bill G a + saved (n := n) (rowTier R d) ≤
      44 * (G.degree a : ℤ) - 44 * (largeDegree G a : ℤ) := by
  subst a
  apply (add_le_add_left (facing_bound geo h d num high) _).trans
  rw [← read_tops geo d num, num,Nat.cast_add,Nat.cast_ofNat]
  exact boundary_sum (fun i : Index n => station G (places R d i))

theorem cluster_paid :
    bill G a ≤ 44 * (G.degree a : ℤ) - 44 * (largeDegree G a : ℤ) := by
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp (by omega)
  let d : G.Dart := ⟨(a,x),e⟩
  let n := G.degree a - 5
  have num : G.degree d.fst = n + 5 := (Nat.sub_add_cancel (show 5 ≤ G.degree a by omega)).symm
  exact (le_add_of_nonneg_right (saved_nonneg _)).trans (rim_paid geo h high d num rfl)

theorem octagon_credit (eight : G.degree a = 8) (two : largeDegree G a = 2) :
    credit G a ≤ 87 := by
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp (by omega)
  let d : G.Dart := ⟨(a,x),e⟩
  have b := rim_paid geo h high d (n := 3) eight rfl
  have num : tops (n := 3) (rowTier R d) = 2 :=
    (read_tops geo d (n := 3) eight).trans two
  have := two_saved _ num
  unfold credit
  omega

end Balance

end
end FourColor.Augment.Local.Straight.Surround
