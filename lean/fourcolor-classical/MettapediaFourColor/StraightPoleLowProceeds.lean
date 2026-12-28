import MettapediaFourColor.StraightPoleLowRules

/-!
# Nonnegative balance at every pentagon and hexagon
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

variable {c d u : W}


open Port.Wheel Parallel Ternary

open Station

def band (k : Station) : Fin 3 :=
  match k with
  | soleFive | otherFive => 0
  | sixSite => 1
  | topSite => 2

theorem read_band (k) : (band k).val + 5 = tier k := by cases k <;> rfl

theorem small_checks (f : Index 0 → Station) (r : LowRules (fun i => tier (f i))) :
    0 ≤ leastSum otherFive (fun i => tier (f i)) ∧
    (tops (fun i => tier (f i)) = 1 → 0 ≤ leastSum soleFive (fun i => tier (f i))) := by
  have check := five_low_check (band (f 0)) (band (f 1)) (band (f 2)) (band (f 3)) (band (f 4))
  have eq : ![tier (f 0),tier (f 1),tier (f 2),tier (f 3),tier (f 4)] =
      (fun i => tier (f i)) := by funext i; fin_cases i <;> rfl
  simp only [read_band,eq] at check
  exact check r

theorem hex_checks (f : Index 1 → Station) (r : LowRules (fun i => tier (f i)))
    (s : Bends (fun i => tier (f i))) : 0 ≤ leastSum sixSite (fun i => tier (f i)) := by
  have check := six_low_check (band (f 0)) (band (f 1)) (band (f 2)) (band (f 3)) (band (f 4))
    (band (f 5))
  have eq : ![tier (f 0),tier (f 1),tier (f 2),tier (f 3),tier (f 4),tier (f 5)] =
      (fun i => tier (f i)) := by funext i; fin_cases i <;> rfl
  simp only [read_band,eq] at check
  exact check r s

include geo in
theorem low_proceeds (h : Guards R) (low : G.degree v ≤ 6) : 0 ≤ proceeds G v := by
  have min := geo.minimum_degree v
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := v)).mp (by omega)
  let d : G.Dart := ⟨(v,x),e⟩
  have small : station G d.fst ≠ topSite := mt (top_iff min).mp (by omega)
  have cases : G.degree d.fst = 5 ∨ G.degree d.fst = 6 :=
    show G.degree v = 5 ∨ G.degree v = 6 by omega
  rcases cases with five|six
  · apply le_trans _ (least_rim geo d (n := 0) five small)
    have c := small_checks (fun i => station G (places R d i)) (small_rules geo h d five low)
    by_cases one : station G d.fst = soleFive
    · rw [one]
      refine c.2 ?_
      obtain ⟨_,u,w⟩ := sole_iff.mp one
      have lo := large_iff.mpr u
      have hi := mt joint_iff.mp w
      exact (read_tops geo d (n := 0) five).trans (show largeDegree G d.fst = 1 by omega)
    rw [show station G d.fst = otherFive by
      unfold station at one ⊢
      split_ifs <;> simp_all]
    exact c.1
  apply le_trans _ (least_rim geo d (n := 1) six small)
  rw [show station G d.fst = sixSite by simp [station,six]]
  exact hex_checks (fun i => station G (places R d i)) (small_rules geo h d six low)
    (no_bends geo h d six)

end
end FourColor.Augment.Local.Straight.Surround
