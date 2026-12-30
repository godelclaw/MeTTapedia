import MettapediaFourColor.LocalPortRollingEntrance

/-!
# Amplifying the count on an individual edge of a strip
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

namespace Current

/-- A positive comparison vector for the ordered three-edge recurrence.
The entries are proportional to 2704, 1947, 3068. -/
def Floor (n : ℕ) (T a b c : ℤ) :=
  59^n * T ≤ 52^n * a ∧
  1947 * (59^n * T) ≤ 2704 * (52^n * b) ∧
  59 * (59^n * T) ≤ 52 * (52^n * c)

variable {T a b c d e : ℤ} {n : ℕ}

theorem Floor.advance (f : Floor n T a b c) (pos : 0 ≤ T) (step : 4 * d = a + 2 * c)
    (last : 2 * e = 2 * b + c) : Floor (n + 1) T c d e := by
  obtain ⟨p,q,r⟩ := f
  have low : 0 ≤ 59^n * T := by positivity
  have j : 4 * (52^n * d) = 52^n * a + 2 * (52^n * c) := by
    linear_combination 52^n * step
  have k : 2 * (52^n * e) = 2 * (52^n * b) + 52^n * c := by
    linear_combination 52^n * last
  unfold Floor
  simp only [pow_succ', mul_assoc]
  exact ⟨by linarith only [r],by linarith only [p,r,j,low],by linarith only [q,r,k]⟩

theorem Floor.exit (f : Floor n T a b c) (last : 2 * e = 2 * b + c) :
    59^(n + 2) * T ≤ 52^(n + 2) * e := by
  obtain ⟨_,q,r⟩ := f
  have k : 2 * (52^n * e) = 2 * (52^n * b) + 52^n * c := by
    linear_combination 52^n * last
  rw [pow_add, pow_add, mul_comm (59^n), mul_comm (52^n), mul_assoc, mul_assoc (52^2)]
  norm_num
  linarith only [q,r,k]

theorem Floor.four {p q r s t u : ℤ} (pos : 0 ≤ T) (small : 0 ≤ b)
    (start : b + 2 * a = 4 * T) (leg : 2 * c = 2 * T + a)
    (l : 4 * d = a + 2 * c) (m : 2 * e = 2 * b + c)
    (j : 4 * p = c + 2 * e) (k : 2 * q = 2 * d + e)
    (g : 4 * r = e + 2 * q) (h : 2 * s = 2 * p + q)
    (i : 4 * t = q + 2 * s) (z : 2 * u = 2 * r + s) : Floor 5 T s t u := by
  have h₁ : 2 * T ≤ s := by linarith
  have h₂ : 3 * T ≤ 2 * t := by linarith
  have h₃ : 9 * T ≤ 4 * u := by linarith
  unfold Floor
  norm_num
  exact ⟨by linarith only [h₁,pos], by linarith only [h₂,pos], by linarith only [h₃,pos]⟩

end Current

end
end FourColor.Augment.Local.Port.Dual.Rolling
