import MettapediaFourColor.LocalPortJunctionLight
import MettapediaFourColor.StraightPoleOppositeWings

/-!
# Four units at a seven, including the bonus between two eights

Away from a bonus, the ends of runs give the first bound. If a
singleton with two tips looks across a seven towards a pair, the
two opposite wings already suffice. When all three runs are
singletons, only two of them need tips.
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open FourColor.Augment.Local.Straight.Surround
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {p a d h : W}

theorem Tips.back (v : Tips R h p) : Tips (reflect R) h p := by
  refine ⟨v.1.back, ?_⟩
  intro r row e
  have s : RimAt R p (fun i => r (0-i)) := backRow row 0
  exact (v.2 _ s e).symm

variable [Finite W] (geo : WheelGeometricDomain.Data R)
include geo

theorem seven_point (left : Corner R h p a) (right : Corner R h d p) (no : ¬ Bonus R h p) :
    seven R h p ≤ endsAt (five G a) (five G p) (five G d) := by
  by_cases t : Light G p
  · have x : five G p = true := by simp [five, t.1]
    rcases light_gap t geo left right with l | l <;>
      simp [seven, t, no, endsAt, x, l]
  simpa only [seven, t, ite_false] using point geo left right

variable {r : Fin 7 → W} (dh : G.degree h = 7) (row : RimAt R h r)

include row in
theorem bonus_cap (extra : Bonus R h (r 0)) : ∑ i, seven R h (r i) ≤ 4 := by
  obtain ⟨d1, _, d3, d4, _, d6⟩ := extra r row rfl
  have small2 : seven R h (r 2) < 2 := by
    by_contra! e
    rcases seven_two e with b | ⟨m, t⟩
    · exact d4 (b _ (row.add 2) rfl).2.1
    have d : G.degree (r 1) = 7 := (bothSeven geo m t (row.order 1) (row.order 2)).1
    omega
  have small5 : seven R h (r 5) < 2 := by
    by_contra! e
    rcases seven_two e with b | ⟨m, t⟩
    · exact d3 (b _ (row.add 5) rfl).2.2.2.2.1
    have d : G.degree (r 6) = 7 := (bothSeven geo m t (row.order 4) (row.order 5)).2
    omega
  have zero (i) (d : G.degree (r i) ≠ 5) : seven R h (r i) = 0 :=
    seven_zero _ _ (by simp [five, d])
  rw [fullSum, zero 1 (by omega), zero 3 d3, zero 4 d4, zero 6 (by omega)]
  have := seven_le R h (r 0)
  omega

include dh row in
theorem across_pair (t : Tips R h (r 1)) (x : G.degree (r 3) = 5)
    (y : G.degree (r 4) = 5) : OppositeWings G := by
  have d2 := (bothSeven geo t.1 t.2 (row.order 0) (row.order 1)).2
  obtain ⟨_, c, s, _, _, dc, _⟩ := middleRow geo t.1 (row.order 0) (row.order 1)
  exact ⟨h, r 2, r 3, r 1, r 4, c, row.spoke 2, row.spoke 3, row.edge geo.triangular 2,
    row.spoke 1, (row.edge geo.triangular 1).symm, row.dist.ne (by decide), row.spoke 4,
    row.edge geo.triangular 3, (s.edge geo.triangular 3).symm, s.spoke 3, dh, d2, x, t.1.1, y, dc⟩

include dh row in
theorem seven_runs (no : ∀ i, ¬ Bonus R h (r i)) (b : Three (five G ∘ r))
    (many : 4 < ∑ i, seven R h (r i)) : OppositeWings G ∨ Pattern R h := by
  obtain ⟨b0, b1, b2, b4, b5, b6⟩ := b
  simp only [Function.comp_apply] at b0 b1 b2 b4 b5 b6
  rw [fullSum, seven_zero R h b0, seven_zero R h b2, seven_zero R h b5] at many
  have bound (i) := seven_le R h (r i)
  have pick (i) (d : 2 ≤ seven R h (r i)) := (seven_two d).resolve_left (no i)
  simp only [five, decide_eq_true_eq] at b1 b4 b6
  have e1 := bound 1
  have e4 := bound 4
  have e6 := bound 6
  by_cases b3 : five G (r 3) = true
  · have pair3 := seven_point geo (p := r 3) (row.order 2) (row.order 3) (no 3)
    have pair4 := seven_point geo (p := r 4) (row.order 3) (row.order 4) (no 4)
    have b4' : five G (r 4) = true := by simp [five, b4]
    change seven R h (r 3) ≤ endsAt (five G (r 2)) (five G (r 3)) (five G (r 4)) at pair3
    change seven R h (r 4) ≤ endsAt (five G (r 3)) (five G (r 4)) (five G (r 5)) at pair4
    simp [endsAt, b2, b3, b4', b5] at pair3 pair4
    have d3 : G.degree (r 3) = 5 := by simpa [five] using b3
    by_cases q : 2 ≤ seven R h (r 1)
    · exact Or.inl (across_pair geo dh row (pick 1 q) d3 b4)
    exact Or.inl (across_pair (reflect_geo geo) dh (backRow row 0)
      (pick 6 (by omega)).back b4 d3)
  rw [seven_zero R h (Bool.eq_false_iff.mpr b3)] at many
  right
  by_cases q : 2 ≤ seven R h (r 6)
  · by_cases u : 2 ≤ seven R h (r 4)
    · exact .inr (.inl (InnerTips.supply geo dh row b1 (pick 4 u).1 (pick 6 q)))
    exact .inr (.inr (InnerTips.supply (reflect_geo geo) dh (backRow row 5) b4
      (pick 1 (by omega)).back.1 (pick 6 q).back))
  exact .inl (OuterTips.supply geo dh row (pick 1 (by omega)) (pick 4 (by omega)) b6)

include dh in
theorem seven_cap (quiet : ¬ OppositeWings G) (off : ¬ Pattern R h) :
    ∑ p ∈ G.neighborFinset h, seven R h p ≤ 4 := by
  by_cases b : ∃ p, G.Adj h p ∧ Bonus R h p
  · obtain ⟨p, link, extra⟩ := b
    obtain ⟨r, row, rfl⟩ := RimAt.around geo dh link
    rw [around row]
    exact bonus_cap geo row extra
  push Not at b
  obtain ⟨a, edge⟩ := (degree_pos_iff_exists_adj (G := G) (v := h)).mp (by omega)
  obtain ⟨r, s, _⟩ := RimAt.around geo dh edge
  by_contra! large
  have bound : 4 < ends (five G ∘ r) := by
    rw [around s] at large
    refine large.trans_le (Finset.sum_le_sum fun i _ => ?_)
    have left := s.order (i - 1)
    rw [sub_add_cancel] at left
    exact seven_point geo left (s.order i) (b _ (s.spoke i))
  obtain ⟨j, hit⟩ := runs _ bound
  rw [around (s.add j)] at large
  have obstruction := seven_runs geo dh (s.add j) (fun i => b _ ((s.add j).spoke i)) hit large
  exact off (obstruction.resolve_left quiet)

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
