import Mettapedia.Combinatorics.WitnessRigidity.SkipLawPins

/-!
# Single-site comparison under arbitrary pinning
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

omit [Fintype I] in
theorem outside (hf : Ignores f i) (x : Bits I) : f (toggle i x) = f x :=
  hf _ _ fun _ he => toggle_else he _

theorem flip_zero (m : Bits I → ℝ) (hf : Ignores f i) :
    (∑ x, m x * (Quiet i x * f x)) =
    ∑ x, m (toggle i x) * (bit i x * f x) := by
  refine Fintype.sum_equiv (flipAt i) _ _ fun x => ?_
  change _ = m (toggle i (toggle i x)) * (bit i (toggle i x) * f (toggle i x))
  rw [twice i x,outside hf x]
  cases hx : x i <;> simp [bit,Quiet,hx]

theorem split_sum (m f : Bits I → ℝ) (i : I) :
    (∑ x, m x * f x) =
    (∑ x, m x * (Quiet i x * f x)) + ∑ x, m x * (bit i x * f x) := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => by cases hx : x i <;> simp [Quiet,bit,hx]

theorem Pins.odds (h : Pins G F z m) (hi : i ∉ F)
    (hf : Ignores f i) (hn : ∀ x, 0 ≤ f x) :
    299 * (∑ x, m x * (bit i x * f x)) ≤ ∑ x, m x * (Quiet i x * f x) := by
  rw [flip_zero _ hf,mul_sum]
  apply sum_le_sum
  intro x _
  by_cases hx : x i = true
  · by_cases hg : m x = 0
    · simp [bit,hx,hg,mul_nonneg (h.pos _) (hn _)]
    · rw [h.switch hi hx (h.support hg).1,mul_assoc]
  · simp [bit,hx]

theorem Pins.fixed_odds (h : Pins G F z m) (hi : i ∉ F)
    (hf : Ignores f i)
    (ho : ∀ x, m x ≠ 0 → f x ≠ 0 → Clear G x i) :
    (∑ x, m x * (Quiet i x * f x)) = 299 * ∑ x, m x * (bit i x * f x) := by
  rw [flip_zero _ hf,mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases hx : x i = true
  · by_cases hu : f x = 0
    · simp [hu]
    · have hp := h.exact hi hx (fun hh => ho _ hh (by rwa [outside hf]))
      rw [hp,mul_assoc]
  · simp [bit,hx]

theorem Pins.fresh (h : Pins G F z m) (hi : i ∉ F) (ho : OpenAt m G i) :
    Fresh m i (1 / 300) := by
  intro f hf
  rw [split_sum m f i,h.fixed_odds hi hf (fun x hx _ => ho x hx)]
  ring

theorem fixed_fresh (h : ∀ x, m x ≠ 0 → x i = z i) :
    Fresh m i (bit i z) := by
  intro f _
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases hx : m x = 0
  · simp [hx]
  · simp only [bit,h x hx]; ring

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipLaw
