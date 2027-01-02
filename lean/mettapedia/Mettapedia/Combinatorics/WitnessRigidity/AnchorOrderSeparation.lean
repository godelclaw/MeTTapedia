import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderEdges

/-!
# All simple cycle signs agree while both exponential rates differ
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open SpokeFit PatternRate
namespace Pentagon

theorem numerical : 40000 * 49^T < (50:ℕ)^T := by decide +kernel

theorem upper_square {v : ℝ} (hv : Envelope (alpha (full Letter) large) v) :
    49 * v^2 < 200 := by
  have hn := numerical
  have hc := large_columns hv
  generalize T = n at hn hc
  have hh : (40000 : ℝ) * 49^n < 50^n := by exact_mod_cast hn
  have h := pow_le_pow_left₀ (pow_nonneg hv.1 _) hc 2
  rw [mul_pow,← pow_mul,← pow_mul,mul_comm n 2,pow_mul,pow_mul,
      show (200 : ℝ)^2 = 40000 by norm_num,show (2 : ℝ)^2 = 4 by norm_num] at h
  have he : (49*v^2)^n < 200^n := by
    rw [mul_pow,show (200 : ℝ) = 50*4 by norm_num,mul_pow]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by positivity))
    rw [← mul_assoc,mul_comm _ (40000:ℝ)]
    exact mul_lt_mul_of_pos_right hh (by positivity)
  exact lt_of_not_ge (fun hg => he.not_ge (pow_le_pow_left₀ (by norm_num) hg _))

theorem gaps {r s u v : ℝ}
    (hr : Rate (cost (full Letter) small) r) (hs : Envelope (alpha (full Letter) small) s)
    (hu : Rate (cost (full Letter) large) u) (hv : Envelope (alpha (full Letter) large) v) :
    r^2 ≤ 49/2 ∧ 49/2 < u^2 ∧ v^2 < 200/49 ∧ 5 ≤ s^2 := by
  have hl := upper_square hv
  have he := product_rate hu hv
  rw [letters] at he
  push_cast at he
  have hh : 5 ≤ s^2 := le_trans (by exact_mod_cast small_code) (hs.2.1 2 (by decide))
  have hg : 10^2 ≤ (u*v)^2 := pow_le_pow_left₀ (by norm_num) he _
  rw [mul_pow] at hg
  refine ⟨by linarith [small_colors hr],?_,by linarith,hh⟩
  have hp := mul_lt_mul_of_pos_left hl (pow_pos (zero_lt_one.trans_le hu.1) 2)
  linarith

theorem separation :
    (∀ x y, SameSign (small x y) (large x y)) ∧
    (∀ C : Cycle (full Letter), SameSign (C.weight small) (C.weight large)) ∧
    ∃ r s u v, Rate (cost (full Letter) small) r ∧ Envelope (alpha (full Letter) small) s ∧
      Rate (cost (full Letter) large) u ∧ Envelope (alpha (full Letter) large) v ∧
      r < u ∧ v < s := by
  obtain ⟨r,hr⟩ := rate (full Letter) normal_small
  obtain ⟨s,hs⟩ := capacity (full Letter) normal_small
  obtain ⟨u,hu⟩ := rate (full Letter) normal_large
  obtain ⟨v,hv⟩ := capacity (full Letter) normal_large
  obtain ⟨ha,hb,hc,hd⟩ := gaps hr hs hu hv
  refine ⟨edge_signs,cycle_signs,r,s,u,v,hr,hs,hu,hv,?_,?_⟩
  · exact lt_of_not_ge (fun hh => hb.not_ge ((pow_le_pow_left₀ (zero_le_one.trans hu.1) hh 2).trans ha))
  have he : v^2 < s^2 := by linarith
  exact lt_of_not_ge (fun hh => he.not_ge (pow_le_pow_left₀ hs.1 hh _))

end Pentagon
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
