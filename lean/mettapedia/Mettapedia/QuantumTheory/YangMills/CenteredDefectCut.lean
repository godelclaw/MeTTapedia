import Mettapedia.QuantumTheory.YangMills.CenteredDefect

/-!
# Extinction near a nested cut

When a plane separates cells at every scale, an edge immediately to
its left stays immediately to its left under projection. Its normal
digit is always the outermost positive digit. On the other side the
corresponding digit is negative. A bounded neighborhood of the plane
projects to these two layers. This gives a finite time bound from
the diameter, shared-edge and merger estimates of a centered evolution.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.QuantumTheory.YangMills.CenteredDefect

open CenteredConnectors

variable {k B K N : ℕ} {x y z : ℕ → Site} {l : ℕ → ℤ}

/-- The cut at scale i lies between the layers l i and l i + 1. -/
def Cut (k : ℕ) (l : ℕ → ℤ) : Prop :=
  ∀ i, l i = (2 * (k : ℤ) + 1) * l (i+1) + k

theorem Cut.bounds (hl : Cut k l) (hz : Address k z) (j : Axis) (i : ℕ) :
    (2*(k : ℤ)+1)^i * (z i j - l i - 1) + 1 ≤ z 0 j - l 0 ∧
    z 0 j - l 0 ≤ (2*(k : ℤ)+1)^i * (z i j - l i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨ha,hb⟩ := mem_tile.mp (hz i) j
    unfold digit at ha hb
    have hc : 0 ≤ (2*(k : ℤ)+1)^i := by positivity
    rw [pow_succ, mul_assoc, mul_assoc]
    constructor
    · refine le_trans (add_le_add_left ?_ _) ih.1
      apply mul_le_mul_of_nonneg_left _ hc
      rw [hl i]
      linarith
    · refine ih.2.trans ?_
      apply mul_le_mul_of_nonneg_left _ hc
      rw [hl i]
      linarith

theorem Cut.off_center (hl : Cut k l) (hk : 1 ≤ k) (hz : Address k z) (j : Axis)
    {i : ℕ} (h₁ : -((2*(k : ℤ)+1)^i) < z 0 j - l 0)
    (h₂ : z 0 j - l 0 ≤ (2*(k : ℤ)+1)^i) : digit k z i ≠ 0 := by
  obtain ⟨ha,hb⟩ := hl.bounds hz j i
  have hc : 0 ≤ (2*(k : ℤ)+1)^i := by positivity
  have hu : z i j - l i ≤ 1 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left (show 1 ≤ z i j - l i - 1 by omega) hc
    omega
  have hd : 0 ≤ z i j - l i := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left (show z i j - l i ≤ -1 by omega) hc
    omega
  intro he
  have he' : z i j - (2*(k:ℤ)+1)*z (i+1) j = 0 := congrFun he j
  rw [hl i] at hu hd
  rcases le_or_gt (z (i+1) j) (l (i+1)) with h|h
  · have := mul_le_mul_of_nonneg_left h (show (0:ℤ) ≤ 2*k+1 by omega)
    linarith
  · have := mul_le_mul_of_nonneg_left (show l (i+1)+1 ≤ z (i+1) j by omega)
      (show (0:ℤ) ≤ 2*k+1 by omega)
    linarith

/-- All locations in this strip are excluded at once. There is no
exceptional count for the transverse coordinates. -/
theorem Evolution.extinction_at_cut {d h : ℕ → ℝ} {C A δ ε : ℝ}
    (e : Evolution k B N x y z d h C A ε) (m : Margin A δ ε K)
    (hl : Cut k l) (j : Axis) {i : ℕ}
    (hi : B + 4*(K+1) ≤ i) (hn : i + (K+1) ≤ N)
    (h₁ : -((2*(k : ℤ)+1)^i) < z 0 j - l 0)
    (h₂ : z 0 j - l 0 ≤ (2*(k : ℤ)+1)^i) :
    size C (d N) (h N) ≤ δ * A^4 := by
  by_contra! survives
  exact hl.off_center e.side e.addr j h₁ h₂ (e.middle_zero m survives hi hn)

end Mettapedia.QuantumTheory.YangMills.CenteredDefect
