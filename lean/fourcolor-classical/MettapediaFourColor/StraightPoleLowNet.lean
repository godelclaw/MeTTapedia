import MettapediaFourColor.StraightPoleBareFee
import MettapediaFourColor.StraightPoleLowProceeds

/-!
# Pentagons and hexagons can pay their whole curvature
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
open Station
open scoped Classical
variable {n : ℕ}

theorem pent_limit (f : Index 0 → Station) (r : LowRules (fun i => tier (f i)))
    (s : Across (fun i => tier (f i))) :
    let w := fun i => tier (f i)
    (∑ i, (quote (kind w) w i - if tops w = 0 then 18 else 0)) ≤ -88 := by
  have check := five_check (band (f 0)) (band (f 1)) (band (f 2)) (band (f 3)) (band (f 4))
  have eq : ![tier (f 0),tier (f 1),tier (f 2),tier (f 3),tier (f 4)] =
      (fun i => tier (f i)) := by funext i; fin_cases i <;> rfl
  simp only [read_band,eq] at check
  exact check r s

theorem hex_limit (f : Index 1 → Station) (r : LowRules (fun i => tier (f i)))
    (s : Bends (fun i => tier (f i))) (t : Opposed (fun i => tier (f i))) :
    let w := fun i => tier (f i)
    (∑ i, (quote sixSite w i + possibleBare w i)) ≤ 0 := by
  have check := six_check (band (f 0)) (band (f 1)) (band (f 2)) (band (f 3)) (band (f 4))
    (band (f 5))
  have eq : ![tier (f 0),tier (f 1),tier (f 2),tier (f 3),tier (f 4),tier (f 5)] =
      (fun i => tier (f i)) := by funext i; fin_cases i <;> rfl
  simp only [read_band,eq] at check
  exact check r s t

include geo in
theorem low_net (h : Guards R) (low : G.degree v ≤ 6) :
    88 * (6 - (G.degree v : ℤ)) + net G v ≤ 0 := by
  have min := geo.minimum_degree v
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := v)).mp (by omega)
  let d : G.Dart := ⟨(v,x),e⟩
  have small : station G d.fst ≠ topSite := mt (top_iff min).mp (by omega)
  have cases : G.degree d.fst = 5 ∨ G.degree d.fst = 6 :=
    show G.degree v = 5 ∨ G.degree v = 6 by omega
  change 88 * (6 - (G.degree d.fst : ℤ)) + net G d.fst ≤ 0
  rcases cases with five|six
  · have c := pent_limit (fun i => station G (places R d i)) (small_rules geo h d five low)
      (across geo h d five)
    let w : Index 0 → ℕ := rowTier R d
    have t : tops w = largeDegree G d.fst := read_tops geo d (n := 0) five
    have a : station G d.fst = kind w := by
      simp only [station,kind,t,five,↓reduceIte,← large_iff,← joint_iff]
      split_ifs <;> first | rfl | omega
    have b : bare G d.fst = if tops w = 0 then 18 else 0 := by
      simp only [bare,BareFive,t,five,← large_iff,true_and,not_lt,nonpos_iff_eq_zero]
    have m : net G d.fst ≤ -88 := by
      rw [net_rim geo d (n := 0) five]
      refine le_trans (Finset.sum_le_sum ?_) c
      intro i _
      rw [no_bare_at_low geo h d (by omega),add_zero,b,a]
      exact sub_le_sub (quote_max _ _ _ _ (a ▸ small) (safe_rim geo d (n := 0) five i)) le_rfl
    omega
  have c := hex_limit (fun i => station G (places R d i)) (small_rules geo h d six low)
    (no_bends geo h d six) (opposed geo h d six)
  have m : net G d.fst ≤ 0 := by
    rw [net_rim geo d (n := 1) six]
    refine le_trans (Finset.sum_le_sum ?_) c
    intro i _
    rw [show bare G d.fst = 0 by simp [bare,BareFive,six],sub_zero]
    apply add_le_add _ (bare_place geo h d six i)
    have hq := quote_max _ _ _ _ small (safe_rim geo d (n := 1) six i)
    rw [show station G d.fst = sixSite by simp [station,six]] at hq ⊢
    exact hq
  omega

end Balance

end
end FourColor.Augment.Local.Straight.Surround
