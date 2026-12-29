import Mettapedia.Combinatorics.WitnessRigidity.SpliceBias

/-!
# Improved overlap concentration for bipartite graph observations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
open Finset CrossRead SkipLaw
open scoped Classical

noncomputable section

open SkipTrace PercentRead

variable {I B : Type*} {G : I → I → Prop} {x y z : Bits I} {i j : I}
variable {U F : Finset I} {d : B → Block I} {a c : B} {w m : Bits I → ℝ}
variable {side : I → Bool} {t : Bool} {O : Bits I → Finset I} {h r e f : ℕ}
variable [Fintype B] [Fintype I]

variable {P : Bits I → Prop} {θ : ℝ}

/-- The two-term decomposition halves both coefficients. -/
theorem shared_price (hs : Across G side) (hl : ∀ i j, G i j → G j i) (hp : 0 < bulk (source G) P)
    (ht : |θ| * 179 ≤ 1/2)
    (hP : ∀ x, P x → hits d a c side t x = r ∧ idle G side t x (shared d a c x) = e) :
    θ * (179 * (r : ℝ) - e) ≤
      128164 * θ^2 * Fintype.card I - 2 * Real.log (bulk (source G) P) := by
  have hm := source_law hl (fun i hi => hs i i hi rfl)
  have hh := pair_deviation hm.toDistribution (d a).fixed (d c).fixed (stable_out d a c) hp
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
  unfold overlap at hh
  unfold shared at he
  rw [he] at hh
  apply le_of_mul_le_mul_left _ hp
  linarith only [hh]

end

end Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
