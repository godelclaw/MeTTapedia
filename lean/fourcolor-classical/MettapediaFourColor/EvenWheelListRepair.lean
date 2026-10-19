import FourColor.Color
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

/-!
# Uniform list reconstruction around an even wheel

Franklin's even-wheel reduction leaves two available colours at every petal.
An even cycle can be coloured from these lists. The argument is uniform in
the circumference: constant forbidden colours permit alternation; otherwise
start immediately after a change, using the preceding forbidden colour,
and proceed greedily. The last list automatically excludes the first colour.

This is the list reconstruction argument, not a geometric occurrence or
planarity theorem for the contracted wheel.

Reference: Philip Franklin, The Four Color Problem, American Journal of
Mathematics 44 (1922), 225–236, pp. 231–232.
-/

namespace FourColor.EvenWheelListRepair

open Color SimpleGraph

noncomputable section

private theorem fourth : ∀ a b c : Color, ∃ d : Color, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  decide +kernel

private def next (a b c : Color) : Color := Classical.choose (fourth a b c)

private theorem next_spec (a b c : Color) :
    next a b c ≠ a ∧ next a b c ≠ b ∧ next a b c ≠ c :=
  Classical.choose_spec (fourth a b c)

private def greedy (a : Color) (blocked : ℕ → Color) (first : Color) : ℕ → Color
  | 0 => first
  | i + 1 => next a (blocked (i + 1)) (greedy a blocked first i)

private theorem greedy_avoids (a : Color) (blocked : ℕ → Color) (first : Color)
    (ha : first ≠ a) (hb : first ≠ blocked 0) (i : ℕ) :
    greedy a blocked first i ≠ a ∧ greedy a blocked first i ≠ blocked i := by
  cases i with
  | zero => exact ⟨ha, hb⟩
  | succ i => exact ⟨(next_spec _ _ _).1, (next_spec _ _ _).2.1⟩

private def colouring_of_next {n : ℕ} (c : Fin (n + 2) → Color)
    (proper : ∀ i, c i ≠ c (i + 1)) : (cycleGraph (n + 2)).Coloring Color :=
  .mk c (by
    intro i j edge
    rcases cycleGraph_adj.mp edge with h | h
    · have eq : i = j + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
      simpa only [eq] using (proper j).symm
    · have eq : j = i + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
      simpa only [eq] using proper i)

/-- Cutting immediately after a change gives a compatible whole cycle. -/
theorem cut_repair (a : Color) {n : ℕ} (blocked : Fin (n + 2) → Color)
    (nonzero : ∀ i, blocked i ≠ a)
    (change : blocked 0 ≠ blocked (Fin.last (n + 1))) :
    ∃ C : (cycleGraph (n + 2)).Coloring Color,
      ∀ i, C i ≠ a ∧ C i ≠ blocked i := by
  let lift : ℕ → Color := fun i => if h : i < n + 2 then blocked ⟨i, h⟩ else a
  let first := blocked (Fin.last (n + 1))
  let c : Fin (n + 2) → Color := fun i => greedy a lift first i.val
  have avoids (i : Fin (n + 2)) : c i ≠ a ∧ c i ≠ blocked i := by
    have hb : first ≠ lift 0 := by simpa [lift, first] using change.symm
    simpa only [c, lift, dite_eq_left i.isLt] using
      greedy_avoids a lift first (nonzero _) hb i.val
  have proper (i : Fin (n + 2)) : c i ≠ c (i + 1) := by
    by_cases bound : i.val + 1 < n + 2
    · have val : (i + 1).val = i.val + 1 := Fin.val_add_one_of_lt' bound
      change greedy a lift first i.val ≠ greedy a lift first (i + 1).val
      rw [val]
      exact (next_spec _ _ _).2.2.symm
    · have last : i = Fin.last (n + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
      subst i
      have wrap : (Fin.last (n + 1) : Fin (n + 2)) + 1 = 0 := by
        apply Fin.ext
        simp
      rw [wrap]
      change c (Fin.last (n + 1)) ≠ first
      exact (avoids _).2
  exact ⟨colouring_of_next c proper, avoids⟩

private theorem exists_change {n : ℕ} (blocked : Fin (n + 2) → Color)
    (different : ¬ ∀ i, blocked i = blocked 0) :
    ∃ k, blocked k ≠ blocked (k - 1) := by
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

/-- An even cycle with one fixed hub colour and one further forbidden
colour at each vertex has a compatible joint colouring. -/
theorem repair (a : Color) {n : ℕ} (even : Even (n + 2))
    (blocked : Fin (n + 2) → Color) (nonzero : ∀ i, blocked i ≠ a) :
    ∃ C : (cycleGraph (n + 2)).Coloring Color,
      ∀ i, C i ≠ a ∧ C i ≠ blocked i := by
  by_cases constant : ∀ i, blocked i = blocked 0
  · obtain ⟨b, hb, hab⟩ : ∃ b : Color, b ≠ a ∧ b ≠ blocked 0 := by
      obtain ⟨b, hb, hab, _⟩ := fourth a (blocked 0) a
      exact ⟨b, hb, hab⟩
    obtain ⟨c, hc, hbc, hcb⟩ := fourth a (blocked 0) b
    let B := cycleGraph.bicoloring_of_even (n + 2) even
    let C : (cycleGraph (n + 2)).Coloring Color := .mk
      (fun i => if B i then b else c) (by
        intro i j edge
        have diff := B.valid edge
        cases hi : B i <;> cases hj : B j <;> simp_all [ne_comm])
    refine ⟨C, fun i => ?_⟩
    change (if B i then b else c) ≠ a ∧ (if B i then b else c) ≠ blocked i
    cases h : B i <;> simp [constant i, hb, hab, hc, hbc]
  · obtain ⟨k, change⟩ := exists_change blocked constant
    let shifted : Fin (n + 2) → Color := fun i => blocked (i + k)
    have cut : shifted 0 ≠ shifted (Fin.last (n + 1)) := by
      have last : (Fin.last (n + 1) : Fin (n + 2)) = -1 := by
        apply Fin.ext
        simp
      simpa only [shifted, zero_add, last, neg_add_eq_sub] using change
    obtain ⟨C, avoids⟩ := cut_repair a shifted (fun i => nonzero _) cut
    let D : (cycleGraph (n + 2)).Coloring Color := .mk (fun i => C (i - k)) (by
      intro i j edge
      apply C.valid
      rcases cycleGraph_adj.mp edge with h | h
      · exact cycleGraph_adj.mpr (Or.inl (by convert h using 1; abel))
      · exact cycleGraph_adj.mpr (Or.inr (by convert h using 1; abel)))
    refine ⟨D, fun i => ?_⟩
    change C (i - k) ≠ a ∧ C (i - k) ≠ blocked i
    simpa only [shifted, sub_add_cancel] using avoids (i - k)

end
end FourColor.EvenWheelListRepair
