import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthLimit

/-!
# The fixed-gap exponent lower bound for signed depth-three circuits
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead CrossMass Concentration Real
open scoped Classical

noncomputable section

open Filter Topology

variable {I W K : Type*} {s q t : Pins I} {x : Bits I} {i : I} {b : Bool}

variable [Fintype I] [DecidableEq I]

variable {p : ℝ} {C : Finset W} {T : W → Pins I} {w d l : ℕ}

variable {B : K → Finset W} {k : K} {A H : ℝ}

variable [Fintype K] {R U : ℝ}

variable [Fintype W] {a c r δ α β : ℝ}

variable {ε η z n x y : ℝ}

omit [DecidableEq I] [Fintype W] [Fintype K] in
theorem nonempty (hg : Computes T B ε η) (he : 0 ≤ ε) (hh : 0 ≤ η) :
    Nonempty K ∧ Nonempty W := by
  have hl := hg.low (fun _ => false) (by simp [weight]; positivity)
  unfold accepts at hl
  push Not at hl
  obtain ⟨k,_⟩ := hl
  obtain ⟨y,_,_⟩ := hg.high (fun _ => true) (by simp [misses]; positivity) k
  exact ⟨⟨k⟩,⟨y⟩⟩

theorem fixed_margin (hx : 0 < x) (hxy : x < y) (hy : y < 1)
    (hz : z < 2+slope x y) (c : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ 8*δ < x ∧ 8*δ < 1-y ∧
      ∀ᶠ n : ℕ in atTop, 1 ≤ log n ∧ -log δ ≤ log n ∧
        4 ≤ δ^2*n ∧ z*log n ≤ bound n (x-8*δ) (y+8*δ) δ (c*log n) := by
  obtain ⟨δ,hd,hl,hr,ht⟩ := perturb hx hxy hy hz
  have hu := (limit (x-8*δ) (y+8*δ) δ c).eventually (lt_mem_nhds ht)
  have he := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨δ,hd,hl,hr,?_⟩
  filter_upwards [he.eventually_ge_atTop 1,he.eventually_ge_atTop (-log δ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (4/δ^2),
    tendsto_natCast_atTop_atTop.eventually hu] with n hn hm hv hb
  change 1 ≤ log n at hn
  exact ⟨hn,hm,by rw [mul_comm];exact (div_le_iff₀ (by positivity)).mp hv,
    ((lt_div_iff₀ (by linarith : 0 < log n)).mp hb).le⟩

def Lower (ε η z : ℝ) (n : ℕ) :=
  ∀ {I W K : Type} [Fintype I] [Fintype W] [Fintype K],
    Fintype.card I = n → ∀ (T : W → Pins I) (B : K → Finset W),
    Computes T B ε η → z * log n ≤ log (1 + (Fintype.card W : ℝ) + Fintype.card K)

/-- Every exponent strictly below the threshold is a lower bound,
uniformly over the top fan-in and all choices of signed terms. -/
theorem eventual_lower (he : 0 < ε) (hh : 0 < η) (hg : ε+η < 1)
    (hz : z < 2+slope ε (1-η)) :
    ∀ᶠ n : ℕ in atTop, Lower ε η z n := by
  let c := max 1 (z+1)
  have hc : 1 ≤ c := le_max_left _ _
  have hz' : z+1 ≤ c := le_max_right _ _
  obtain ⟨δ,hd,hx,hy,ht⟩ := fixed_margin he (by linarith : ε < 1-η)
    (by linarith) hz c
  filter_upwards [ht,eventually_gt_atTop 0] with n hn hn'
  obtain ⟨hn,hm,hv,hb⟩ := hn
  intro I W K _ _ _ hI T B h
  obtain ⟨hK,hW⟩ := nonempty h he.le hh.le
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hk : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hw : (0:ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  by_cases hk' : z*log n ≤ log (Fintype.card K)
  · exact hk'.trans (log_le_log hk (by linarith))
  have hu : 1 ≤ c*log n := one_le_mul_of_one_le_of_one_le hc hn
  have hq : log (Fintype.card K / δ) ≤ c*log n := by
    rw [log_div hk.ne' hd.ne']
    linarith only [hk',hm,mul_le_mul_of_nonneg_right hz' (by linarith : 0 ≤ log n)]
  have he' := logarithmic h hd hx (by linarith) hg.le (by rwa [hI]) hu hq
  rw [hI] at he'
  exact hb.trans (he'.trans (log_le_log hw (by linarith)))

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
