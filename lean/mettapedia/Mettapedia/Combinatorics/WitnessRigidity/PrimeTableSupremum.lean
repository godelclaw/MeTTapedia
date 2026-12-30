import Mettapedia.Combinatorics.WitnessRigidity.PrimeTableExtremal

/-!
# The supremum of minimum read-once size ratios is strict for every positive budget
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
open Finset CrossRead
open scoped Classical

noncomputable section

variable {b : ℕ}

theorem exceeds (hb : 0 < b) (c : ℚ) (hc : c < 2^b) :
    ∃ r ∈ Doubled b, c < r := by
  obtain ⟨s,hs⟩ := exists_nat_gt ((2:ℚ)^b/(2^b-c))
  have hd : 0 < (2:ℚ)^b-c := sub_pos.mpr hc
  have hp : 0 < (s:ℚ) := lt_trans (by positivity) hs
  obtain ⟨r,hr,hl⟩ := lower_ratios hb (show 1 ≤ s from (show 0 < s by exact_mod_cast hp))
  refine ⟨r,hr,lt_of_not_ge fun h => ?_⟩
  have he := (div_lt_iff₀ hd).mp hs
  linarith [mul_le_mul_of_nonneg_left h hp.le]

theorem supremum {S : Set ℚ} (hb : 0 < b) (hd : Doubled b ⊆ S) (hr : S ⊆ Ratios b) :
    IsLUB S ((2:ℚ)^b) ∧ (2:ℚ)^b ∉ S := by
  refine ⟨⟨fun r h => (upper hb r (hr h)).le,?_⟩,fun h => (upper hb _ (hr h)).false⟩
  intro c hu
  by_contra! hc
  obtain ⟨r,h,hc'⟩ := exceeds hb c hc
  exact hc'.not_ge (hu (hd h))

theorem all_projections (hb : 0 < b) :
    IsLUB (Ratios b) ((2:ℚ)^b) ∧ (2:ℚ)^b ∉ Ratios b :=
  supremum hb (subset b) (Set.Subset.refl _)

theorem one_lookup (hb : 0 < b) :
    IsLUB (Doubled b) ((2:ℚ)^b) ∧ (2:ℚ)^b ∉ Doubled b :=
  supremum hb (Set.Subset.refl _) (subset b)

end

end Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
