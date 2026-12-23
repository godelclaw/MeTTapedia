import MettapediaFourColor.LocalPortMeasure

/-!
# A finite orbit cannot have a one-way entrance

Keep a separate count for each return diagram at the chosen colour
difference. A forced mask injects the entire source fibre into the
next one. Around a loop all those inequalities are equalities, even
in each diagram used by a step. An extra entrance using a diagram
unavailable at that step therefore has zero weight.
-/
namespace FourColor.Augment.Local.Port.Dual.PlanarCuts
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

variable {k : ℕ} [NeZero k] {m : Fin k → Fin k} {a : Ink}
  {w v : Word k} {t u : Fin k → F2} {i j : Fin k}

namespace Measure

variable {b : Measure k}

/-- Each positive part of the source must admit the indicated mask. -/
def Push (b : Measure k) (w : Word k) (a : Ink) (t : Fin k → F2) :=
  ∀ m, 0 < b.part a w m → Selects m t

theorem Push.part_le (h : b.Push w a t) (nz : a ≠ 0) (m) :
    b.part a w m ≤ b.part a (paint w a t) m := by
  by_cases pos : 0 < b.part a w m
  · exact (b.equal nz (h m pos) w).le
  exact le_trans (le_of_not_gt pos) (Nat.zero_le _)

theorem Push.mass_le (h : b.Push w a t) (nz : a ≠ 0) :
    b.mass w ≤ b.mass (paint w a t) := by
  rw [← b.total w a, ← b.total (paint w a t) a]
  exact Finset.sum_le_sum fun m _ => h.part_le nz m

theorem positive_part (h : 0 < b.mass w) (a : Ink) : ∃ m, 0 < b.part a w m := by
  rw [← b.total w a] at h
  by_contra! no
  exact h.ne (Finset.sum_eq_zero fun m _ => Nat.eq_zero_of_le_zero (no m)).symm

theorem positive_mass (h : 0 < b.part a w m) : 0 < b.mass w := by
  rw [← b.total w a]
  exact lt_of_lt_of_le h (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))

theorem transfer (h : 0 < b.part a w m) (nz : a ≠ 0) (yes : Selects m t) :
    0 < b.mass (paint w a t) := positive_mass ((b.equal nz yes w) ▸ h :
      0 < b.part a (paint w a t) m)

/-- Enter a loop at its last step. The second mask must also work
on some witness at the predecessor of the loop entry. -/
theorem enter (nz : a ≠ 0) (loop : b.Push w a t)
    (back : b.mass (paint w a t) ≤ b.mass w)
    (extra : b.Push v a u) (same : paint v a u = paint w a t)
    (pos : 0 < b.mass v) : 0 < b.mass (paint w a u) := by
  obtain ⟨m,hit⟩ := positive_part pos a
  have yes := extra m hit
  apply transfer (m := m) _ nz yes
  rw [b.equal nz yes,same] at hit
  by_contra miss
  rw [← b.total w a,← b.total (paint w a t) a] at back
  exact (not_lt_of_ge back) (Finset.sum_lt_sum (fun n _ => loop.part_le nz n)
    ⟨m, Finset.mem_univ _, lt_of_le_of_lt (le_of_not_gt miss) hit⟩)

end Measure
end
end FourColor.Augment.Local.Port.Dual.PlanarCuts
