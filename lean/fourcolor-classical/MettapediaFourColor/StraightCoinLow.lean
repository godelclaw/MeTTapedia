import MettapediaFourColor.StraightCoinAccount

/-!
# Discharge low vertices by the two flanks of each edge
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel Parallel Ternary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

namespace Pay
open Station
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {n : ℕ} [Fintype W] (geo : WheelGeometricDomain.Data R) {v : W}

namespace Account

/-- Sufficient inequalities for the two low degrees. Each bound concerns
one vertex and must hold for every ring allowed by the geometric tests. -/
structure Low (c : Account) : Prop where
  extra : 0 ≤ c.bare
  five : ∀ a b d e g : Fin 3,
    let f : Index 0 → ℕ := ![a.val+5,b.val+5,d.val+5,e.val+5,g.val+5]
    LowRules f → Across f →
    (∑ i, (c.quote (Balance.kind f) f i - if tops f = 0 then c.bare else 0)) ≤ -c.unit
  six : ∀ a b d e g j : Fin 3,
    let f : Index 1 → ℕ := ![a.val+5,b.val+5,d.val+5,e.val+5,g.val+5,j.val+5]
    LowRules f → Bends f → Opposed f →
    (∑ i, (c.quote sixSite f i + c.bonus f i)) ≤ 0

set_option maxRecDepth 32768 in
theorem coin_low : Low coin := by
  constructor <;> decide +kernel

variable (c : Account) (ok : c.Low)
include ok

theorem pent_limit (f : Index 0 → Station) (r : LowRules (fun i => tier (f i)))
    (s : Across (fun i => tier (f i))) :
    let w := fun i => tier (f i)
    (∑ i, (c.quote (Balance.kind w) w i - if tops w = 0 then c.bare else 0)) ≤ -c.unit := by
  have check := ok.five (band (f 0)) (band (f 1)) (band (f 2)) (band (f 3)) (band (f 4))
  have eq : ![tier (f 0),tier (f 1),tier (f 2),tier (f 3),tier (f 4)] =
      (fun i => tier (f i)) := by funext i; fin_cases i <;> rfl
  simp only [read_band,eq] at check
  exact check r s

theorem hex_limit (f : Index 1 → Station) (r : LowRules (fun i => tier (f i)))
    (s : Bends (fun i => tier (f i))) (t : Opposed (fun i => tier (f i))) :
    let w := fun i => tier (f i)
    (∑ i, (c.quote sixSite w i + c.bonus w i)) ≤ 0 := by
  have check := ok.six (band (f 0)) (band (f 1)) (band (f 2)) (band (f 3)) (band (f 4))
    (band (f 5))
  have eq : ![tier (f 0),tier (f 1),tier (f 2),tier (f 3),tier (f 4),tier (f 5)] =
      (fun i => tier (f i)) := by funext i; fin_cases i <;> rfl
  simp only [read_band,eq] at check
  exact check r s t

include geo in
theorem low_net (h : Guards R) (low : G.degree v ≤ 6) :
    c.unit * (6 - (G.degree v : ℤ)) + c.net G v ≤ 0 := by
  have min := geo.minimum_degree v
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := v)).mp (by omega)
  let d : G.Dart := ⟨(v,x),e⟩
  have small : station G d.fst ≠ topSite := mt (top_iff min).mp (by omega)
  have cases : G.degree d.fst = 5 ∨ G.degree d.fst = 6 :=
    show G.degree v = 5 ∨ G.degree v = 6 by omega
  change c.unit * (6 - (G.degree d.fst : ℤ)) + c.net G d.fst ≤ 0
  rcases cases with five|six
  · have checked := pent_limit c ok (fun i => station G (places R d i))
      (small_rules geo h d five low)
      (across geo h d five)
    let w : Index 0 → ℕ := rowTier R d
    have t : tops w = largeDegree G d.fst := read_tops geo d (n := 0) five
    have a : station G d.fst = Balance.kind w := by
      simp only [station,Balance.kind,t,five,↓reduceIte,← large_iff,← joint_iff]
      split_ifs <;> first | rfl | omega
    have b : c.extra G d.fst = if tops w = 0 then c.bare else 0 := by
      simp only [extra,BareFive,t,five,← large_iff,true_and,not_lt,nonpos_iff_eq_zero]
    have m : c.net G d.fst ≤ -c.unit := by
      rw [net_rim geo c d (n := 0) five]
      refine le_trans (Finset.sum_le_sum ?_) checked
      intro i _
      rw [extra_zero geo c h d (by omega),add_zero,b,a]
      exact sub_le_sub (low_read c (Balance.kind w) (station G (places R d i))
        (station G (places R d (i+1))) (station G (places R d (i+1+1))) (a ▸ small)).le le_rfl
    rw [five]
    simp only [Nat.cast_ofNat,show (6:ℤ)-5=1 by decide,mul_one]
    omega
  have checked := hex_limit c ok (fun i => station G (places R d i)) (small_rules geo h d six low)
    (no_bends geo h d six) (opposed geo h d six)
  have m : c.net G d.fst ≤ 0 := by
    rw [net_rim geo c d (n := 1) six]
    refine le_trans (Finset.sum_le_sum ?_) checked
    intro i _
    rw [show c.extra G d.fst = 0 by simp [extra,BareFive,six],sub_zero]
    apply add_le_add _ (upper_extra geo c ok.extra h d six i)
    have hq := (low_read c _ (station G (places R d i)) (station G (places R d (i+1)))
      (station G (places R d (i+1+1))) small).le
    rw [show station G d.fst = sixSite by simp [station,six]] at hq ⊢
    exact hq
  rw [six]
  simpa only [Nat.cast_ofNat,sub_self,mul_zero,zero_add] using m

end Account

end Pay
end
end FourColor.Augment.Local.Straight.Surround
