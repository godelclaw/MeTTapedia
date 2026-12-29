import Mettapedia.Combinatorics.WitnessRigidity.ServiceGapPool

/-!
# The orthogonal residual and the pool contribution dominate every clipped load
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ServiceGap
open Finset Service SpliceMasks ServiceChoice
open scoped Classical BigOperators

noncomputable section


theorem token_cover : PackingBound.Covers apart (fun t => (contribution t : ℚ)) 7506 := by
  have he := PackingBound.incidence (R := apart) (fun p => (tokens p : ℚ)) fits
    (fun p => Nat.cast_nonneg _) (fun _ _ => separate)
  simp_rw [contribution_sum,token_total] at he
  exact he

theorem finite_domination : ∀ a b c : Entry,
    18 * gain a b c ≤ 3 * contribution ![a,b,c] + 14 * rayCredit ![a,b,c] := by
  decide

theorem domination (t : Tile) :
    (onTile gain t : ℚ) ≤ (1/6) * contribution t + (7/9) * rayCredit t := by
  have he := finite_domination (t 0) (t 1) (t 2)
  rw [show ![t 0,t 1,t 2] = t by funext i; fin_cases i <;> rfl] at he
  have hh : 18 * (onTile gain t : ℚ) ≤ 3 * contribution t + 14 * rayCredit t := by
    unfold onTile
    exact_mod_cast he
  linarith only [hh]

theorem service_cover :
    PackingBound.Covers apart (fun t => (onTile gain t : ℚ)) (3907/3) := by
  have h := (token_cover.scale (by norm_num : (0 : ℚ) ≤ 1/6)).add
    (ray_cover.scale (by norm_num : (0 : ℚ) ≤ 7/9))
  rw [show (1/6 : ℚ) * 7506 + 7/9 * 66 = 3907/3 by norm_num] at h
  exact h.mono domination

end

end Mettapedia.Combinatorics.WitnessRigidity.ServiceGap
