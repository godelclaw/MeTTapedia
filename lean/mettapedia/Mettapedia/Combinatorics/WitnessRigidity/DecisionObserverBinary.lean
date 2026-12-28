import Mettapedia.Combinatorics.WitnessRigidity.DecisionObserverRays
import Mettapedia.Combinatorics.WitnessRigidity.DecisionObserverColor

/-!
# Exactly which distinctions a lossless two-action observer must retain
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DecisionObserver
open Finset JointTest
open scoped Classical

variable {I X Y Z A : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype A] [Nonempty A]

noncomputable section

variable {B : I → X → Bool → ℝ} {K : X → Y → ℝ} {s : Finset I} {p : I → ℝ}

def diff (B : I → X → Bool → ℝ) (x : X) (i : I) := B i x true - B i x false

omit [Fintype X] in
theorem delta (B : I → X → Bool → ℝ) (s : Finset I) (p : I → ℝ) (x : X) :
    cost s p (diff B x) = reward B s p x true - reward B s p x false := by
  simp [reward,diff,cost,mul_sub,sum_sub_distrib]

omit [Fintype X] [Fintype Y] in
theorem signs (y : Y) :
    Agrees B K s p y ↔
      ∀ x z, 0 < K x y → 0 < K z y →
        0 ≤ cost s p (diff B x) * cost s p (diff B z) := by
  simp only [delta]
  constructor
  · rintro ⟨a,ha⟩ x z hx hz
    have hh (u) (hu : 0 < K u y) (b) : reward B s p u b ≤ reward B s p u a :=
      (at_most _ _ _ _ _).trans_eq (ha u hu).symm
    cases a
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hh x hx _)) (sub_nonpos.mpr (hh z hz _))
    exact mul_nonneg (sub_nonneg.mpr (hh x hx _)) (sub_nonneg.mpr (hh z hz _))
  intro h
  by_cases hn : ∀ x, 0 < K x y → reward B s p x false ≤ reward B s p x true
  · refine ⟨true,fun x hx => le_antisymm (at_most _ _ _ _ _) ?_⟩
    exact sup'_le _ _ (by rintro (_|_) _ <;> first | exact hn x hx | exact le_rfl)
  push Not at hn
  obtain ⟨x,hx,he⟩ := hn
  refine ⟨false,fun z hz => le_antisymm (at_most _ _ _ _ _) ?_⟩
  apply sup'_le
  rintro (_|_) _
  · exact le_rfl
  by_contra! hh
  exact (h x z hx hz).not_gt (mul_neg_of_neg_of_pos (sub_neg.mpr he) (sub_pos.mpr hh))

theorem binary_iff (hk : Channel K) :
    Transfers B (coarse B K) 0 ↔
      ∀ y x z, 0 < K x y → 0 < K z y → Compatible (diff B x) (diff B z) := by
  rw [lossless_iff hk]
  constructor
  · intro h y x z hx hz
    exact compatible_iff.mp fun s p hp => (signs y).mp (h s p hp y) x z hx hz
  intro h s p hp y
  exact (signs y).mpr fun x z hx hz => compatible_iff.mpr (h y x z hx hz) s p hp

end

end Mettapedia.Combinatorics.WitnessRigidity.DecisionObserver
