import MettapediaFourColor.LocalPortJunctionRuns

/-!
# An overloaded seven always supplies a repair

The calculation with bits bounds the number of run ends. Only
payments actually made are used to supply interior degrees.
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p h : W}

def Hit (R : Data G) (h : W) : Prop :=
  (∃ z, Chart Fork.frame R z ∧ z (Fork.frame.base (5 : Fin 9)) = h) ∨
  (∃ z, Chart Arch.frame R z ∧ z (Arch.frame.base (6 : Fin 10)) = h)

theorem around {n : ℕ} [NeZero n] {r : Fin n → W} (row : RimAt R h r) (f : W → ℕ) :
    ∑ p ∈ G.neighborFinset h, f p = ∑ i, f (r i) := by
  symm
  apply Finset.sum_bij (fun i _ => r i)
  · exact fun i _ => (G.mem_neighborFinset _ _).mpr (row.spoke i)
  · exact fun _ _ _ _ e => row.dist e
  · intro y hy
    obtain ⟨i, e⟩ := row.covers ((G.mem_neighborFinset _ _).mp hy)
    exact ⟨i, Finset.mem_univ _, e⟩
  exact fun _ _ => rfl

theorem none (R : Data G) (h : W) (off : five G p = false) : pay R h p = 0 := by
  have n : G.degree p ≠ 5 := by simpa [five] using off
  have m : ¬Middle R h p := fun e => n e.1
  have a : ¬Flank R h p := fun e => n e.1
  simp only [pay, m, a, ite_false]

theorem fullSum (w : Fin 7 → ℕ) :
    ∑ i, w i = w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + w 6))))) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  rfl

variable [Finite W] (dh : G.degree h = 7)
include geo dh

theorem three_runs {r : Fin 7 → W} (row : RimAt R h r) (b : Three (five G ∘ r))
    (many : 4 < ∑ i, pay R h (r i)) : Hit R h := by
  obtain ⟨b0, _, b2, b4, b5, _⟩ := b
  simp only [Function.comp_apply] at b0 b2 b4 b5
  rw [fullSum, none R h b0, none R h b2, none R h b5,
    isolated geo (p := r 1) (row.order 0) (row.order 1) b0 b2,
    isolated geo (p := r 6) (row.order 5) (row.order 6) b5 b0] at many
  by_cases b3 : five G (r 3) = true
  · rw [beside geo (p := r 3) (row.order 2) (row.order 3) (.inr b4),
      beside geo (p := r 4) (row.order 3) (row.order 4) (.inl b3)] at many
    have u : Middle R h (r 1) ∧ Middle R h (r 6) ∧
        (Sevens R h (r 1) ∨ Sevens R h (r 6)) ∧ (Flank R h (r 3) ∨ Flank R h (r 4)) := by
      split_ifs at many <;> first | omega | tauto
    refine Or.inl (Fork.supply geo dh row u.1 u.2.1 ?_ u.2.2.2)
    rcases u.2.2.1 with f | f
    · exact (bothSeven geo u.1 f (row.order 0) (row.order 1)).1
    exact (bothSeven geo u.2.1 f (row.order 5) (row.order 6)).2
  have no : five G (r 3) = false := Bool.eq_false_iff.mpr b3
  rw [none R h no, isolated geo (p := r 4) (row.order 3) (row.order 4) no b5] at many
  have u : Middle R h (r 1) ∧ Middle R h (r 6) ∧ Middle R h (r 4) ∧
      (Sevens R h (r 1) ∨ Sevens R h (r 6)) ∧ (Sevens R h (r 6) ∨ Sevens R h (r 4)) := by
    split_ifs at many <;> first | omega | tauto
  refine Or.inr (Arch.supply geo dh row u.1 u.2.1 ?_ ?_ u.2.2.1)
  · rcases u.2.2.2.1 with f | f
    · exact (bothSeven geo u.1 f (row.order 0) (row.order 1)).1
    exact (bothSeven geo u.2.1 f (row.order 5) (row.order 6)).2
  rcases u.2.2.2.2 with f | f
  · exact (bothSeven geo u.2.1 f (row.order 5) (row.order 6)).1
  exact (bothSeven geo u.2.2.1 f (row.order 3) (row.order 4)).2

theorem overload (large : 4 < ∑ p ∈ G.neighborFinset h, pay R h p) : Hit R h := by
  obtain ⟨a, edge⟩ := (degree_pos_iff_exists_adj (G := G) (v := h)).mp (by omega)
  obtain ⟨r, row, _⟩ := RimAt.around geo dh edge
  have bound : 4 < ends (five G ∘ r) := by
    rw [around row] at large
    refine large.trans_le (Finset.sum_le_sum fun i _ => ?_)
    have left := row.order (i - 1)
    rw [sub_add_cancel] at left
    exact point geo left (row.order i)
  obtain ⟨j, hit⟩ := runs _ bound
  rw [around (row.add j)] at large
  exact three_runs geo dh (row.add j) hit large

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
