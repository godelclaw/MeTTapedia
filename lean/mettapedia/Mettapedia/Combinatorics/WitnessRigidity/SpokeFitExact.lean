import Mettapedia.Combinatorics.WitnessRigidity.SpokeFitCertificate
import Mettapedia.Combinatorics.WitnessRigidity.SpokeFitPower

/-!
# Sharp finite bounds under independent repetition

On d spoke cuts the worst ordered price obstruction has size 21^d.
Only 4d+1 levels are needed to attain it. Requiring all prices to
coincide loses at most that linear factor.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpokeFit
open Matrix Priced Petersen Finset

abbrev Words (d : ℕ) := Fin d → Idx
abbrev spoke (d : ℕ) := repeatTest edge d

theorem repeated_lower (d : ℕ) : Blocks (spoke d) univ (21^d) (d*4+1) :=
  power_levels (k := 4) lower21 d

theorem repeated_upper {d r : ℕ} (h : Triangular (spoke d) univ r) :
    r ≤ 21^d := by
  simpa only [Fintype.card_fin] using power_upper weighted_fits U V factorization h

theorem repeated_rank (d : ℕ) : (power weighted d).rank = 21^d := by
  have eq := power_mul U V d
  rw [factorization] at eq
  refine le_antisymm ?_ (rank_lower (power_fits weighted_fits d) (repeated_lower d).triangular)
  rw [eq]
  simpa only [Fintype.card_fun, Fintype.card_fin] using
    (rank_mul_le_left (power U d) (power V d)).trans (rank_le_card_width _)

theorem repeated_minimum {d : ℕ} {K : Type*} [Field K]
    (A : Matrix (Words d) (Words d) K) (fit : Fits (spoke d) A) :
    21^d ≤ A.rank :=
  rank_lower fit (repeated_lower d).triangular

theorem repeated_bound {d : ℕ} {P : Type*} [LinearOrder P] (p : Words d → P) :
    width (spoke d) (fixed p) univ ≤ 21^d :=
  repeated_upper (triangular_of_le le_rfl (p := p))

theorem repeated_optimal (d : ℕ) :
    ∃ p : Words d → Fin (d*4+1), width (spoke d) (fixed p) univ = 21^d := by
  obtain ⟨p, low⟩ := blocks_iff.mp (repeated_lower d)
  exact ⟨p, le_antisymm (repeated_bound p) low⟩

theorem repeated_free (d : ℕ) :
    freeWidth (spoke d) univ ≤ 21^d ∧
    21^d ≤ (d*4+1) * freeWidth (spoke d) univ :=
  ⟨free_upper fun _ => repeated_upper, power_free (k := 4) lower21 d⟩

theorem repeated_small {d : ℕ} {P : Type*} [LinearOrder P]
    (p : Words d → P) (s : Finset (Words d)) :
    Small (spoke d) (fixed p) s (21^d) :=
  width_spec.mp (repeated_bound p) _ (subset_univ _)

theorem repeated_forced (d : ℕ) :
    ∃ (p : Words d → Fin (d*4+1)) (s : Finset (Words d)), s.card = 21^d ∧
      ∀ a ⊆ s, Covers (spoke d) (fixed p) s a → a = s := by
  obtain ⟨p, e⟩ := repeated_optimal d
  obtain ⟨s, _, priv, size⟩ := width_attained (spoke d) (fixed p) univ
  exact ⟨p, s, size.trans e, fun _ sub cov => Subset.antisymm sub (priv.forced sub cov)⟩

end Mettapedia.Combinatorics.WitnessRigidity.SpokeFit
