import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphMoves

/-!
# An integer certificate for the eight-cycle
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
open Finset CrossRead PortLine TripleCNF SkipLaw
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Eight

def score (m : Plane) :=
  12 + ((∑ i, 3 * spin m i) + ((∑ i, 2 * (spin m i * spin m (i+3))) +
        ∑ j : Fin 4, spin m (first j) * spin m (first j + 4)))

theorem score_eq (m : Plane) : spectrum move cost m = score m := by
  simp [spectrum,score,Fintype.sum_option,Fintype.sum_sum_type,move,cost,walsh_add,pair_score]

set_option maxHeartbeats 1500000 in
theorem nonnegative : ∀ m, 0 ≤ spectrum move cost m := by
  simp_rw [score_eq]
  apply all_words
  simp only [score,Site,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  decide +kernel

theorem lower {A K : Type*} [Fintype A] [Fintype K] {f : (A → Plane) → K}
    (h : Proper (Power A Related) f) :
    14 ^ Fintype.card A ≤ Fintype.card K * 3 ^ Fintype.card A := by
  have he := fourier_bound nonnegative support h
  rw [total,mass] at he
  have hv : (14 : ℤ) ^ Fintype.card A ≤ (Fintype.card K : ℤ) * 3 ^ Fintype.card A := by
    apply le_of_mul_le_mul_right _ (pow_pos (by decide : (0 : ℤ) < 4) (Fintype.card A))
    rw [← mul_pow,mul_assoc,← mul_pow]
    exact he
  exact_mod_cast hv

end Eight

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
