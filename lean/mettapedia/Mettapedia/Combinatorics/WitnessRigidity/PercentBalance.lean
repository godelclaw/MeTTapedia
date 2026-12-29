import Mettapedia.Combinatorics.WitnessRigidity.PercentOverlap
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mettapedia.Combinatorics.WitnessRigidity.PercentScore

/-!
# Uniform concentration for the intersection exclusive to two blocks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace
open scoped Classical

noncomputable section

variable {I B : Type*} {G : I → I → Prop} {x y z : Bits I} {i j : I}
variable {U F : Finset I} {d : B → Block I} {a c : B} {w m : Bits I → ℝ}
variable {side : I → Bool} {t : Bool} {O : Bits I → Finset I} {h r e f : ℕ}
variable [Fintype B] [Fintype I]

variable {P : Bits I → Prop} {θ : ℝ}

/-- Applies to any passing stratum defined by the two counts, regardless
of which other strata use the same boundary states. -/
theorem balance (hs : Across G side) (hl : ∀ i j, G i j → G j i) (hp : 0 < bulk (source G) P)
    (ht : |θ| * 179 ≤ 1/2)
    (hP : ∀ x, P x → hits d a c side t x = r ∧ idle G side t x (shared d a c x) = e) :
    θ * (179 * (r : ℝ) - e) ≤
      256328 * θ^2 * Fintype.card I - 4 * Real.log (bulk (source G) P) := by
  have hm := source_law hl (fun i hi => hs i i hi rfl)
  have hh := overlap_deviation hm.toDistribution (d a).fixed (d c).fixed (stable_out d a c) hp
    (score_bound G side t) ht (neutral_row hs hl t)
  have he : reading (source G) P (score G side t) (shared d a c) =
      bulk (source G) P * (179 * (r : ℝ) - e) := by
    rw [reading,bulk,sum_mul]
    apply sum_congr rfl
    intro x _
    by_cases hw : keep (source G) P x = 0
    · simp [hw]
    obtain ⟨hg,hx⟩ := kept hw
    rw [score_sum (hm.support hg).1,← (hP _ hx).1,← (hP _ hx).2,hits]
  unfold shared at he
  rw [he] at hh
  apply le_of_mul_le_mul_left _ hp
  linarith only [hh]

/-- A fixed discrepancy of linear size forces exponentially small mass. -/
theorem balance_square (hs : Across G side) (hl : ∀ i j, G i j → G j i)
    (hp : 0 < bulk (source G) P)
    (hP : ∀ x, P x → hits d a c side t x = r ∧ idle G side t x (shared d a c x) = e) :
    (179 * (r : ℝ) - e)^2 ≤ -4101248 * Fintype.card I * Real.log (bulk (source G) P) := by
  obtain ⟨x,_,hx⟩ := from_bulk hp
  have hr : (r : ℝ) ≤ Fintype.card I := by
    rw [← (hP _ hx).1]
    exact Nat.cast_le.mpr (card_le_univ _)
  have he : (e : ℝ) ≤ Fintype.card I := by
    rw [← (hP _ hx).2]
    exact Nat.cast_le.mpr (card_le_univ _)
  rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card I)).eq_or_lt with hn|hn
  · have hh : 179 * (r : ℝ) - e = 0 := by
      linarith [Nat.cast_nonneg (α := ℝ) r,Nat.cast_nonneg (α := ℝ) e]
    rw [hh,← hn]
    norm_num
  let s := 179 * (r : ℝ) - e
  have ht : |s / (512656 * Fintype.card I)| * 179 ≤ 1/2 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < (512656:ℝ) * Fintype.card I),div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    have hb : |s| ≤ 179 * Fintype.card I := by
      unfold s
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) r,Nat.cast_nonneg (α := ℝ) e]
    linarith only [hb,hn]
  have hw := balance hs hl hp ht hP
  unfold s at hw
  field_simp at hw
  linarith only [hw]

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
