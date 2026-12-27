import Mettapedia.Combinatorics.WitnessRigidity.LocalDistributionPrice

/-!
# A lower bound on variation within observation classes
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LocalDistribution
open Finset SimpleGraph
open scoped Classical

variable {A I Ω : Type*} [Fintype A] [Fintype I] [Fintype Ω]

noncomputable section

/-- The two sides of each equation can be averages of observations
of the same kind at different sites. -/
def Between (lo hi v : ℚ) : Prop := lo ≤ v ∧ v ≤ hi

theorem variation (D : I → Deletion A Ω) (w : I → ℚ) (z : Ω → ℚ)
    (base : Ω) (hb : z base = 1)
    (hz : ∀ x, 0 ≤ z x) (h : ∀ x, z x ≠ 0 → 0 ≤ price D w x)
    (lo hi : I → ℚ)
    (hs : ∀ i, Between (lo i) (hi i) (z (D i).small))
    (hf : ∀ i, Between (lo i) (hi i) (∑ c, z ((D i).full c))) :
    price D w base ≤ ∑ i, |w i| * (hi i - lo i) := by
  apply obstruction D w z base hb hz h
  intro i
  apply abs_le.mpr
  rw [neg_sub]
  exact ⟨sub_le_sub (hf i).1 (hs i).2,sub_le_sub (hf i).2 (hs i).1⟩

/-- Different equations may have different error scales, including
zero on exact identities. -/
theorem budget (D : I → Deletion A Ω) (w : I → ℚ) (z : Ω → ℚ)
    (base : Ω) (hb : z base = 1)
    (hz : ∀ x, 0 ≤ z x) (h : ∀ x, z x ≠ 0 → 0 ≤ price D w x)
    (cost : I → ℚ) (ε : ℚ) (he : ∀ i, |(D i).gap z| ≤ cost i * ε) :
    price D w base ≤ (∑ i, |w i| * cost i) * ε := by
  rw [sum_mul]
  simp_rw [mul_assoc]
  exact obstruction D w z base hb hz h _ he

theorem impossible (D : I → Deletion A Ω) (w : I → ℚ) (z : Ω → ℚ)
    (base : Ω) (hb : z base = 1)
    (hz : ∀ x, 0 ≤ z x) (h : ∀ x, z x ≠ 0 → 0 ≤ price D w x)
    (hp : 0 < price D w base) (he : ∀ i, (D i).gap z = 0) : False := by
  have hh := obstruction D w z base hb hz h (fun _ => 0) (by simp [he])
  simp only [mul_zero,sum_const_zero] at hh
  exact hp.not_ge hh

end

end Mettapedia.Combinatorics.WitnessRigidity.LocalDistribution
