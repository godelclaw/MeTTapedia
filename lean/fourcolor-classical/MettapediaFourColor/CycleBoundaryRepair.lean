import MettapediaFourColor.EvenWheelListRepair

/-!
# Joint cycle repair from a change in the forbidden boundary colour

The greedy cut argument does not require even circumference when the
boundary colours are nonconstant. An odd comparison cycle, in turn,
cannot have a proper colouring avoiding two distinct colours.
-/
namespace FourColor.CycleBoundaryRepair
open SimpleGraph Color

noncomputable section

theorem nonconstant (a : Color) {n : ℕ} (blocked : Fin (n + 2) → Color)
    (nonzero : ∀ i, blocked i ≠ a)
    (different : ¬ ∀ i, blocked i = blocked 0) :
    ∃ C : (cycleGraph (n + 2)).Coloring Color,
      ∀ i, C i ≠ a ∧ C i ≠ blocked i := by
  have changes : ∃ k, blocked k ≠ blocked (k - 1) := by
    by_contra! same
    apply different
    have edge_eq (i j : Fin (n + 2)) (edge : (cycleGraph (n + 2)).Adj i j) :
        blocked i = blocked j := by
      rcases cycleGraph_adj.mp edge with h | h
      · have eq : i - 1 = j := by
          have eq := sub_eq_iff_eq_add.mp h
          rw [eq]
          abel
        simpa only [eq] using same i
      · have eq : j - 1 = i := by
          have eq := sub_eq_iff_eq_add.mp h
          rw [eq]
          abel
        have h : blocked j = blocked i := by simpa only [eq] using same j
        exact h.symm
    have along {u v : Fin (n + 2)} (walk : (cycleGraph (n + 2)).Walk u v) :
        blocked u = blocked v := by
      induction walk with
      | nil => rfl
      | cons edge walk ih => exact (edge_eq _ _ edge).trans ih
    intro i
    obtain ⟨walk⟩ := (cycleGraph_connected (n := n + 1)).preconnected i 0
    exact along walk
  obtain ⟨k, change⟩ := changes
  let shifted : Fin (n + 2) → Color := fun i => blocked (i + k)
  have cut : shifted 0 ≠ shifted (Fin.last (n + 1)) := by
    have last : (Fin.last (n + 1) : Fin (n + 2)) = -1 := by
      apply Fin.ext
      simp
    simpa only [shifted, zero_add, last, neg_add_eq_sub] using change
  obtain ⟨C, avoids⟩ := EvenWheelListRepair.cut_repair a shifted (fun i => nonzero _) cut
  let D : (cycleGraph (n + 2)).Coloring Color := .mk (fun i => C (i - k)) (by
    intro i j edge
    apply C.valid
    rcases cycleGraph_adj.mp edge with h | h
    · exact cycleGraph_adj.mpr (Or.inl (by convert h using 1; abel))
    · exact cycleGraph_adj.mpr (Or.inr (by convert h using 1; abel)))
  refine ⟨D, fun i => ?_⟩
  change C (i - k) ≠ a ∧ C (i - k) ≠ blocked i
  simpa only [shifted, sub_add_cancel] using avoids (i - k)

private theorem two_values : ∀ a b x u v : Color,
    b ≠ a → x ≠ a → x ≠ b → u ≠ a → u ≠ b → v ≠ a → v ≠ b → u ≠ v →
    decide (u = x) ≠ decide (v = x) := by decide +kernel

private theorem third : ∀ a b : Color, ∃ x : Color, x ≠ a ∧ x ≠ b :=
  by decide +kernel

theorem not_two_colours {n : ℕ} (odd : Odd (n + 2))
    (a b : Color) (apart : b ≠ a) (value : Fin (n + 2) → Color)
    (first : ∀ i, value i ≠ a) (second : ∀ i, value i ≠ b)
    (proper : ∀ i, value i ≠ value (i + 1)) : False := by
  obtain ⟨x, xa, xb⟩ := third a b
  let C : (cycleGraph (n + 2)).Coloring Bool := .mk
    (fun i => decide (value i = x)) (by
      intro i j edge
      have distinct : value i ≠ value j := by
        rcases cycleGraph_adj.mp edge with h | h
        · have same : i = j + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
          simpa only [same] using (proper j).symm
        · have same : j = i + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
          simpa only [same] using proper i
      exact two_values a b x (value i) (value j) apart xa xb
        (first i) (second i) (first j) (second j) distinct)
  have bound := C.colorable.chromaticNumber_le
  rw [chromaticNumber_cycleGraph_of_odd (n + 2) (by omega) odd] at bound
  norm_num at bound

end
end FourColor.CycleBoundaryRepair
