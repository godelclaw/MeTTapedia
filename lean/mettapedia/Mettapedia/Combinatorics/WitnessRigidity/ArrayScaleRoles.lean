import Mettapedia.Combinatorics.WitnessRigidity.ArrayScaleFraction

/-!
# Choosing integer core and outer multiplicities before the number of columns grows
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
open Finset
open scoped Classical

noncomputable section

open ArrayDesign ArrayPlane ArrayAssembly ArraySpread Real Filter Topology
open TwoFamilies (arrayMinimum pairMinimum)

variable {b r l n p d s m w u k t v : ℕ}
variable {x y z a c h C X α β ε δ : ℝ} {M N W : ℕ → ℕ}


theorem roles (ha : 0 < α) (hc : curve α < C) :
    ∃ b r : ℕ, 2 ≤ b ∧ 0 < r ∧ ((b:ℝ)+r)^2 < C*twice b r ∧
      α*twice b r < r*((b:ℝ)+r) := by
  obtain ⟨y,hy,hy',he,hh⟩ := fraction ha hc
  have hc' : 0 < C := lt_trans (zero_lt_one.trans_le (curve_ge _)) hc
  obtain ⟨v,hv,hv',hv''⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((eventually_linear 3 (sub_pos.mpr hy')).and
      (eventually_linear (4*C) (sub_pos.mpr hh)))).exists
  let r := ⌈y*v⌉₊
  have hl : y*(v:ℝ) ≤ r := Nat.le_ceil _
  have hu : (r:ℝ) ≤ y*(v:ℝ)+1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ y*(v:ℝ))).le
  have hr : r+2 ≤ v := by
    exact_mod_cast (show (r:ℝ)+2 ≤ (v:ℝ) by linarith)
  have hr' : 0 < r := by
    exact_mod_cast lt_of_lt_of_le (by positivity : 0 < y*(v:ℝ)) hl
  have hd : ((v-r:ℕ):ℝ)+r = v := by exact_mod_cast (show v-r+r = v by omega)
  refine ⟨v-r,r,by omega,hr',rounded_fraction ha hc' hy hy' he (by omega) ?_ ?_ ?_⟩
  · rwa [hd]
  · rwa [hd]
  rwa [hd]

theorem margins (ha : 0 < α) (hc : curve α < C) :
    ∃ (b r : ℕ) (X ε : ℝ), 2 ≤ b ∧ 0 < r ∧ 0 < ε ∧ ε < 1 ∧
      b+(r:ℝ)*(1+ε) < X ∧ X^2 < C*twice b r ∧ α*twice b r < r*(1-ε)*X := by
  obtain ⟨b,r,hb,hr,hl,hu⟩ := roles ha hc
  obtain ⟨X,hx,hx'⟩ := exists_between ((Real.lt_sqrt (by positivity)).mpr hl)
  have hp : 0 < X := lt_of_le_of_lt (by positivity) hx
  have he := hu.trans (mul_lt_mul_of_pos_left hx (by positivity : 0 < (r:ℝ)))
  obtain ⟨ε,hε,hh⟩ := exists_between
    (by have := sub_pos.mpr hx; have := sub_pos.mpr he
        positivity : 0 < min 1 (min ((X-((b:ℝ)+r))/r) ((r*X-α*twice b r)/(r*X))))
  rw [lt_min_iff,lt_min_iff] at hh
  obtain ⟨hε',ha',hb'⟩ := hh
  rw [lt_div_iff₀ (by positivity)] at ha' hb'
  exact ⟨b,r,X,ε,hb,hr,hε,hε',by linarith,(Real.lt_sqrt hp.le).mp hx',by linarith⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
