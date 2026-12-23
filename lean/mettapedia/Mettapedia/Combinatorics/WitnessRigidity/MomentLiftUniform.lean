import Mettapedia.Combinatorics.WitnessRigidity.InspectionLiftTraffic
import Mettapedia.Combinatorics.WitnessRigidity.MomentPriceAcceptance
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Symmetrizing the successful names at any prescribed count
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MomentLift
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
open InspectionLift MomentPrice CompletionMoment
variable {W : Type*} [Fintype W] [DecidableEq W] {k n : ℕ}
def color (s : Finset W) (a : W) := decide (a ∈ s)

theorem tally_color (s : Finset W) : tally (color s) = s.card := by
  simp [tally,color]

def uniform (W : Type*) [Fintype W] (n : ℕ) (_s : Facet W n) :=
  1 / ((Fintype.card W).choose n : ℝ)

omit [DecidableEq W] in
theorem uniform_law (hn : n ≤ Fintype.card W) : Law (uniform W n) := by
  have hh : (0 : ℝ) < (Fintype.card W).choose n := by exact_mod_cast Nat.choose_pos hn
  refine ⟨fun _ => by unfold uniform; positivity,?_⟩
  unfold uniform
  rw [sum_const,card_univ,nsmul_eq_mul,positions,one_div,mul_inv_cancel₀ hh.ne']

omit [Fintype W] in
theorem sees (s : Finset W) (t : Finset W) :
    pattern s ∅ (color t) = (if s ⊆ t then 1 else 0) := by
  by_cases h : s ⊆ t
  · have hh : ∀ a ∈ s, a ∈ t := fun _ ha => h ha
    simpa [pattern,color,JointTest.bit,h] using hh
  obtain ⟨a,ha,hn⟩ := not_subset.mp h
  have hh : ¬ ∀ a ∈ s, a ∈ t := fun he => hn (he a ha)
  simp [pattern,color,JointTest.bit,hh,h]

theorem probability (s : Finset W) (n : ℕ) :
    mean (uniform W n) (pattern s ∅ ∘ color ∘ Subtype.val) =
      (((univ.powersetCard n).filter (s ⊆ ·)).card : ℝ) / (Fintype.card W).choose n := by
  rw [mean]
  simp only [Function.comp_apply,sees,uniform,one_div,mul_comm
    (((Fintype.card W).choose n : ℝ)⁻¹),← sum_mul]
  have hh := sum_attach (univ.powersetCard n) (fun t => if s ⊆ t then (1:ℝ) else 0)
  conv_rhs at hh => rw [sum_boole]
  rw [div_eq_mul_inv]
  exact congrArg (· * _) hh

theorem moment (s : Finset W) (hn : n ≤ Fintype.card W) :
    mean (uniform W n) (pattern s ∅ ∘ color ∘ Subtype.val) =
      (n.choose s.card : ℝ) / (Fintype.card W).choose s.card := by
  rw [probability]
  by_cases hs : s.card ≤ n
  · rw [card_filter_powersetCard_subset s univ n (subset_univ _) hs,card_univ]
    have h₁ : ((Fintype.card W).choose n : ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.choose_pos hn).ne'
    have h₂ : ((Fintype.card W).choose s.card : ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.choose_pos (card_le_univ s)).ne'
    rw [div_eq_div_iff h₁ h₂,mul_comm,mul_comm (n.choose _ : ℝ)]
    exact_mod_cast (Nat.choose_mul (n := Fintype.card W) hs).symm
  have he : (univ.powersetCard n).filter (s ⊆ ·) = ∅ := by
    refine filter_eq_empty_iff.mpr fun t ht hst => hs ?_
    exact (card_le_card hst).trans (mem_powersetCard.mp ht).2.le
  simp [he,Nat.choose_eq_zero_of_lt (not_le.mp hs)]

end Mettapedia.Combinatorics.WitnessRigidity.MomentLift
