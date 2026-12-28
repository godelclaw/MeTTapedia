import Mettapedia.Combinatorics.WitnessRigidity.DecisionObserverChannel

/-!
# Composing stochastic observations and their price losses
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DecisionObserver
open Finset JointTest
open scoped Classical

variable {I X Y Z A : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype A] [Nonempty A]

noncomputable section

variable {B : I → X → A → ℝ} {C : I → Y → A → ℝ} {D : I → Z → A → ℝ}
  {t p ε δ : I → ℝ} {s : Finset I}

variable {K : X → Y → ℝ} {L : Y → Z → ℝ}

def compose (K : X → Y → ℝ) (L : Y → Z → ℝ) (x : X) (z : Z) :=
  ∑ y, K x y * L y z

omit [Fintype X] in
theorem Channel.compose (hk : Channel K) (hl : Channel L) :
    Channel (DecisionObserver.compose K L) := by
  constructor
  · intro x z
    exact sum_nonneg fun y _ => mul_nonneg (hk.nn x y) (hl.nn y z)
  intro x
  unfold DecisionObserver.compose
  rw [sum_comm]
  simp only [← mul_sum,hl.total,mul_one,hk.total]

omit [Fintype Z] [Fintype A] [Nonempty A] in
theorem coarse_compose (B : I → X → A → ℝ) (K : X → Y → ℝ) (L : Y → Z → ℝ) :
    coarse B (compose K L) = coarse (coarse B K) L := by
  funext i z a
  simp only [coarse,compose,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  exact sum_congr rfl fun x _ => by ring

omit [Nonempty A] in
theorem transfer_compose (h : Transfers B (coarse B K) ε)
    (g : Transfers (coarse B K) (coarse (coarse B K) L) δ) :
    Transfers B (coarse B (compose K L)) (ε+δ) := by
  rw [coarse_compose]
  exact h.chain g

theorem lossless_compose (hk : Channel K) (hl : Channel L) :
    Transfers B (coarse B (compose K L)) 0 ↔
      Transfers B (coarse B K) 0 ∧ Transfers (coarse B K) (coarse (coarse B K) L) 0 := by
  rw [coarse_compose]
  constructor
  · intro h
    exact ⟨by simpa using h.chain (hl.reverse (coarse B K)),
      by simpa using (hk.reverse B).chain h⟩
  rintro ⟨h,g⟩
  simpa using h.chain g

end

end Mettapedia.Combinatorics.WitnessRigidity.DecisionObserver
