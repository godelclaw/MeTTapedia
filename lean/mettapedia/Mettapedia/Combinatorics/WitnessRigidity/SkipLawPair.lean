import Mettapedia.Combinatorics.WitnessRigidity.SkipLawOdds

/-!
# Conditioning on a free isolated edge
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipLaw
open Finset CrossMass CrossRead
open scoped Classical

variable {I : Type*}

noncomputable section

variable {G : I → I → Prop} {x y : Bits I} {i j : I} {S : Finset I}
variable [Fintype I] {m : Bits I → ℝ}
variable {F : Finset I} {z : Bits I}
variable {f : Bits I → ℝ}

def Available (m : Bits I → ℝ) (G : I → I → Prop) (i j : I) :=
  ∀ x, m x ≠ 0 → ∀ k, G i k → k ≠ j → x k = false

omit [Fintype I] in
theorem away_flip (hf : Away i j f) : Away j i f :=
  fun x y he => hf x y fun k h₁ h₂ => he k h₂ h₁

omit [Fintype I] in
theorem other_quiet (hf : Away i j f) (hn : i ≠ j) :
    Ignores (fun x => Quiet j x * f x) i :=
  fun x y he => by simp [Quiet,he j (Ne.symm hn),hf x y fun k h₁ _ => he k h₁]

theorem Pins.pair_odds (h : Pins G F z m) (hi : i ∉ F) (ho : Available m G i j)
    (he : G i j) (hf : Away i j f) :
    (∑ x, m x * (Quiet i x * (Quiet j x * f x))) =
      299 * ∑ x, m x * (bit i x * f x) := by
  have hn : i ≠ j := by rintro rfl; exact h.loop _ he
  rw [h.fixed_odds hi (other_quiet hf hn) (by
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
  · have hg := (h.support hx).1 he hh
    simp [Quiet,hg]
  · simp [bit,hh]

theorem Pins.no_both (h : Pins G F z m) (he : G i j)
    (f : Bits I → ℝ) :
    (∑ x, m x * (bit i x * (bit j x * f x))) = 0 := by
  apply sum_eq_zero
  intro x _
  by_cases hx : m x = 0
  · simp [hx]
  by_cases hh : x i = true
  · simp [bit,(h.support hx).1 he hh]
  · simp [bit,hh]

theorem two_split (m f : Bits I → ℝ) (i j : I) :
    (∑ x, m x * f x) =
    (∑ x, m x * (Quiet i x * (Quiet j x * f x))) +
    (∑ x, m x * (bit i x * f x)) + (∑ x, m x * (bit j x * f x)) -
    (∑ x, m x * (bit i x * (bit j x * f x))) := by
  simp only [← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  cases hx : x i <;> cases hy : x j <;> simp [hx,hy,Quiet,bit]

theorem Pins.pair_mean (h : Pins G F z m) (hi : i ∉ F) (hj : j ∉ F)
    (ho : Available m G i j) (ho' : Available m G j i) (he : G i j) (hf : Away i j f) :
    (∑ x, m x * (bit i x * f x)) = (1 / 301) * ∑ x, m x * f x := by
  have ha := h.pair_odds hi ho he hf
  have hb := h.pair_odds hj ho' (h.sym _ _ he) (away_flip hf)
  simp_rw [mul_left_comm (Quiet j _) (Quiet i _)] at hb
  rw [two_split m f i j,h.no_both he]
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipLaw
