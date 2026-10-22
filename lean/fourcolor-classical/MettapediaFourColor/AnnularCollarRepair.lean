import MettapediaFourColor.AnnularCollar
import MettapediaFourColor.CappedAnnulusRepair
import MettapediaFourColor.EvenWheelListRepair

/-!
# Reconstruction of a two-row collar from one complete field

The outer alternate vertices read their colours from the same smaller cap.
Franklin's even-cycle law colours the inner row. Each of the eight remaining
degree-three tips then avoids its three actual neighbours. No annular-length
colour certificate or independent boundary choices are introduced.
-/

namespace FourColor.AnnularCollar

open SimpleGraph CappedAnnulus
set_option backward.isDefEq.respectTransparency false

noncomputable section

private theorem fourth : ∀ a b c : Color, ∃ d : Color, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  decide +kernel
private def spare (a b c : Color) : Color := Classical.choose (fourth a b c)
private theorem spare_spec (a b c : Color) :
    spare a b c ≠ a ∧ spare a b c ≠ b ∧ spare a b c ≠ c := Classical.choose_spec (fourth a b c)

def freeColumn (c : Column) : Column := if c.val%2 = 0 then c else c+1
def blockedIndex (side : Bool) (c : Column) : Fin 9 := collapse side (outer (freeColumn c))

theorem blocked_edge : ∀ side : Bool, ∀ c : Column,
    CoupledCapTemplates.collapsed.graph.Adj 0 (blockedIndex side c) := by decide +kernel
theorem outer_block : ∀ side : Bool, ∀ c d : Column, d = c ∨ d = c+1 →
    collapse side (outer d) = 0 ∨ collapse side (outer d) = blockedIndex side c := by
  decide +kernel
theorem outer_cycle : ∀ side : Bool, ∀ c d : Column, (cycleGraph 16).Adj c d →
    CoupledCapTemplates.collapsed.graph.Adj
      (collapse side (outer c)) (collapse side (outer d)) := by
  decide +kernel

def value (side : Bool) (C : CoupledCapTemplates.collapsed.graph.Coloring Color)
    (D : (cycleGraph 16).Coloring Color) (v : Cap) : Color :=
  match position v with
  | .root => C 0
  | .tip j => spare (C 0) (D (first j)) (D (first j+1))
  | .petal c => D c
  | .outer c => C (collapse side (outer c))

@[simp] theorem value_place (side : Bool) (C : CoupledCapTemplates.collapsed.graph.Coloring Color)
    (D : (cycleGraph 16).Coloring Color) (p : Place) :
    value side C D (ofPlace p) = match p with
      | .root => C 0
      | .tip j => spare (C 0) (D (first j)) (D (first j+1))
      | .petal c => D c
      | .outer c => C (collapse side (outer c)) := by
  simp only [value,position_ofPlace]

theorem value_valid (side : Bool) (C : CoupledCapTemplates.collapsed.graph.Coloring Color)
    (D : (cycleGraph 16).Coloring Color)
    (avoid : ∀ c : Column, D c ≠ C 0 ∧ D c ≠ C (blockedIndex side c)) :
    ∀ u v, graph.Adj u v → value side C D u ≠ value side C D v := by
  have valid : ∀ p q : Place, placeAdj p q →
      value side C D (ofPlace p) ≠ value side C D (ofPlace q) := by
    rintro (_ | j | c | c) (_ | k | d | d) edge
    all_goals simp only [placeAdj] at edge
    all_goals simp only [value_place]
    · exact (spare_spec (C 0) (D (first k)) (D (first k+1))).1.symm
    · exact (avoid d).1.symm
    · exact (spare_spec (C 0) (D (first j)) (D (first j+1))).1
    · rcases edge with rfl | rfl
      · exact (spare_spec (C 0) (D (first j)) (D (first j+1))).2.1
      · exact (spare_spec (C 0) (D (first j)) (D (first j+1))).2.2
    · exact (avoid c).1
    · rcases edge with rfl | rfl
      · exact (spare_spec (C 0) (D (first k)) (D (first k+1))).2.1.symm
      · exact (spare_spec (C 0) (D (first k)) (D (first k+1))).2.2.symm
    · exact D.valid edge
    · rcases outer_block side c d edge with zero | block
      · rw [zero]; exact (avoid c).1
      · rw [block]; exact (avoid c).2
    · rcases outer_block side d c edge with zero | block
      · rw [zero]; exact (avoid d).1.symm
      · rw [block]; exact (avoid d).2.symm
    · exact C.valid (outer_cycle side c d edge)
  intro u v edge
  rw [← ofPlace_position u,← ofPlace_position v] at edge ⊢
  exact valid _ _ ((adj_ofPlace _ _).mp edge)

theorem value_fixed (side : Bool) (C : CoupledCapTemplates.collapsed.graph.Coloring Color)
    (D : (cycleGraph 16).Coloring Color) (v : Cap) (outside : v ∉ active) :
    value side C D v = C (collapse side v) := by
  rw [← ofPlace_position v] at outside ⊢
  generalize position v = p at *
  cases p with
  | root =>
    rw [value_place]
    congr 1
  | tip j =>
    have h : tip j ∈ active := by change 1 ≤ j.val+1 ∧ j.val+1 < 25; have := j.isLt; omega
    exact (outside h).elim
  | petal c =>
    have h : petal c ∈ active := by change 1 ≤ 9+c.val ∧ 9+c.val < 25; have := c.isLt; omega
    exact (outside h).elim
  | outer c => exact value_place side C D (.outer c)

theorem repairs : CappedAnnulus.Repairs projection active := by
  intro side C
  obtain ⟨D,avoid⟩ := EvenWheelListRepair.repair (n := 14) (C 0) (by decide +kernel)
    (fun c => C (blockedIndex side c)) (fun c => (C.valid (blocked_edge side c)).symm)
  exact ⟨.mk (value side C D) (fun edge => value_valid side C D avoid _ _ edge),
    value_fixed side C D⟩

end
end FourColor.AnnularCollar
