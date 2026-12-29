import Mettapedia.Combinatorics.WitnessRigidity.PercentStable

/-!
# Probabilities at a free site and an isolated edge
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw
open scoped Classical

noncomputable section

variable {I : Type*} [Fintype I] {G : I → I → Prop} {F S U : Finset I}
variable {m : Bits I → ℝ} {a : ℝ} {x y z : Bits I} {i j : I}

variable {f : Bits I → ℝ}

theorem Law.odds (h : Law G F z a m) (hi : i ∉ F)
    (hf : Ignores f i) (hn : ∀ x, 0 ≤ f x) :
    a * (∑ x, m x * (bit i x * f x)) ≤ ∑ x, m x * (Quiet i x * f x) := by
  rw [flip_zero _ hf,mul_sum]
  apply sum_le_sum
  intro x _
  by_cases hx : x i = true
  · by_cases hg : m x = 0
    · simp [bit,hx,hg,mul_nonneg (h.pos _) (hn _)]
    · rw [h.switch hi hx (h.support hg).1,mul_assoc]
  · simp [bit,hx]

theorem Law.fixed (h : Law G F z a m) (hi : i ∉ F)
    (hf : Ignores f i) (ho : ∀ x, m x ≠ 0 → f x ≠ 0 → Clear G x i) :
    (∑ x, m x * (Quiet i x * f x)) = a * ∑ x, m x * (bit i x * f x) := by
  rw [flip_zero _ hf,mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases hx : x i = true
  · by_cases hu : f x = 0
    · simp [hu]
    · have hp := h.flip hi hx (fun hh => ho _ hh (by rwa [outside hf]))
      rw [hp,mul_assoc]
  · simp [bit,hx]

theorem Law.fresh (h : Law G F z a m) (ha : 0 < a) (hi : i ∉ F) (ho : OpenAt m G i) :
    Fresh m i (1 / (a+1)) := by
  intro f hf
  rw [split_sum m f i,h.fixed hi hf (fun x hx _ => ho x hx)]
  field_simp

theorem Law.pair (h : Law G F z a m) (hi : i ∉ F) (ho : Available m G i j)
    (he : G i j) (hf : Away i j f) :
    (∑ x, m x * (Quiet i x * (Quiet j x * f x))) =
      a * ∑ x, m x * (bit i x * f x) := by
  have hn : i ≠ j := by rintro rfl; exact h.loop _ he
  rw [h.fixed hi (other_quiet hf hn) (by
    intro x hx hh k hk
    by_cases hj : k = j
    · subst k
      cases hu : x j
      · rfl
      · simp [Quiet,hu] at hh
    · exact ho _ hx k hk hj)]
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases hx : m x = 0
  · simp [hx]
  by_cases hh : x i = true
  · simp [Quiet,(h.support hx).1 he hh]
  · simp [bit,hh]

theorem Law.mean (h : Law G F z a m) (ha : 0 < a) (hi : i ∉ F) (hj : j ∉ F)
    (ho : Available m G i j) (ho' : Available m G j i) (he : G i j) (hf : Away i j f) :
    (∑ x, m x * (bit i x * f x)) = 1 / (a+2) * ∑ x, m x * f x := by
  have hu := h.pair hi ho he hf
  have hv := h.pair hj ho' (h.sym _ _ he) (away_flip hf)
  simp_rw [mul_left_comm (Quiet j _) (Quiet i _)] at hv
  have hh := mul_left_cancel₀ ha.ne' (hu.symm.trans hv)
  have hn : (∑ x, m x * (bit i x * (bit j x * f x))) = 0 := by
    apply sum_eq_zero
    intro x _
    by_cases hx : m x = 0
    · simp [hx]
    · by_cases h₁ : x i = true
      · simp [bit,(h.support hx).1 he h₁]
      · simp [bit,h₁]
  rw [two_split m f i,hn,hu,← hh]
  field_simp
  ring

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
