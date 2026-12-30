import MettapediaFourColor.StraightAngleFlow

/-!
# Every five sends forty units and every six breaks even or sends more
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

include geo

theorem read_low (d : G.Dart) (num : G.degree d.fst = n + 5)
    (low : G.degree d.fst ≤ 6) : net R d.fst = -total (n := n) (rowTier R d) := by
  let h (i : Index n) := farL R (spoke R d i).symm
  have t : tier (station G d.fst) = n + 5 := by
    have q := tier_of (geo.minimum_degree d.fst)
    have r := geo.minimum_degree d.fst
    rcases (by omega : G.degree d.fst = 5 ∨ G.degree d.fst = 6) with a|a
    · exact (q.1.mpr a).trans (a.symm.trans num)
    · exact (q.2.1.mpr a).trans (a.symm.trans num)
  rw [read geo d num,← conservation _ h,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨l,r,a,b⟩ := window geo d num i
  have lo : G.degree (spoke R d i).fst ≤ 6 := by rw [spoke_centre]; exact low
  rw [entry,ite_eq_left lo]
  simp only [ask,centre,spoke_centre,t,l,r,a,b,spoke_code,
    jump geo d num i,h]

theorem low_net (safe : Guards R) (low : G.degree v ≤ 6) :
    net R v + (if G.degree v = 5 then 40 else 0) ≤ 0 := by
  have min := geo.minimum_degree v
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := v)).mp (by omega)
  let d : G.Dart := ⟨(v,x),e⟩
  change net R d.fst + (if G.degree d.fst = 5 then 40 else 0) ≤ 0
  rcases (show G.degree d.fst = 5 ∨ G.degree d.fst = 6 from by
    change G.degree v = 5 ∨ G.degree v = 6; omega) with five|six
  · let f (i : Index 0) := station G (places R d i)
    have t := five_check (band (f 0)) (band (f 1)) (band (f 2))
      (band (f 3)) (band (f 4))
    have eq : ![tier (f 0),tier (f 1),tier (f 2),tier (f 3),tier (f 4)] =
        rowTier (n := 0) R d := by funext i; fin_cases i <;> rfl
    simp only [read_band,eq] at t
    have b := t ⟨small_rules geo safe d five low,across geo safe d five⟩
    rw [read_low geo d (n := 0) five low,ite_eq_left five]
    omega
  · let f (i : Index 1) := station G (places R d i)
    have t := six_check (band (f 0)) (band (f 1)) (band (f 2))
      (band (f 3)) (band (f 4)) (band (f 5))
    have eq : ![tier (f 0),tier (f 1),tier (f 2),tier (f 3),tier (f 4),tier (f 5)] =
        rowTier (n := 1) R d := by funext i; fin_cases i <;> rfl
    simp only [read_band,eq] at t
    have b := t ⟨small_rules geo safe d six low,no_bends geo safe d six,opposed geo safe d six⟩
    rw [read_low geo d (n := 1) six low,ite_eq_right (by omega)]
    omega

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle
