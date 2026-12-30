import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthLoss
import Mettapedia.Combinatorics.WitnessRigidity.SelectiveBankReduction

/-!
# A superquadratic witness requirement independent of the number of filters
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation CrossMass Concentration PromiseDepth Real SkipSparse SkipLoad SkipTrace
open scoped Classical

noncomputable section

open Filter Topology

variable {I W K : Type} {Ω : Type*} [Fintype I] [Fintype Ω] {G : I → I → Prop}
variable {R : Bits I → W → Prop} {d : W} {F : K → Finset W} {x : Bits I}
variable {μ : Ω → ℝ} {a : Ω → K} {U : Ω → Finset I} {t : ℝ}

variable {s : ℕ}

variable {z b : ℝ} {n m k : ℕ}

theorem absorb (hn : 20 ≤ n) (hk : k ≤ 4*(n+1)) (hb : 2 < b)
    (hz : log 2 ≤ (b-z)*log n)
    (h : b*log n ≤ log (1+(m:ℝ)+k)) :
    z * log n ≤ log m := by
  have hn' : (20:ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (k:ℝ) ≤ 4*((n:ℝ)+1) := by exact_mod_cast hk
  have hp : (0:ℝ) < n := by linarith
  have he : (n:ℝ)^2 ≤ 1+(m:ℝ)+k := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow]
    push_cast
    exact (mul_le_mul_of_nonneg_right hb.le (log_nonneg (by linarith))).trans h
  have hf : 1+(k:ℝ) ≤ m := by
    nlinarith only [he,hn',hk']
  have hm : (0:ℝ) < m := by linarith
  have hu := h.trans (log_le_log (by positivity)
    (by linarith : 1+(m:ℝ)+k ≤ 2*m))
  rw [log_mul (by norm_num) hm.ne'] at hu
  linarith

/-- Uniform in the source graph, witness universe, seed distribution and
index set. Only the expected number of sites on the blank input is bounded. -/
theorem witness_count (ht : 1 ≤ t) (hz : z < thresholdExponent t) :
    ∀ᶠ n : ℕ in atTop, ∀ {I W K : Type} {Ω : Type*}
      [Fintype I] [Fintype Ω] [Fintype W] {G : I → I → Prop} {s : ℕ}
      {R : Bits I → W → Prop} {F : K → Finset W} {d : W}
      {μ : Ω → ℝ} {a : Ω → K} {U : Ω → Finset I},
      Fintype.card I = n → Sparse G s → 99 * n ≤ (arcs G).card →
      Promise G R F d → Signed R → TraceLaw R F μ U a t →
      z * log n ≤ log (Fintype.card W) := by
  obtain ⟨he,hh,hq⟩ := parameters ht
  obtain ⟨b,hb,hb'⟩ := exists_between (max_lt hq hz)
  obtain ⟨hb,hz⟩ := max_lt_iff.mp hb
  have hl := eventual_lower he (by norm_num : (0:ℝ) < 1/3) hh hb'
  filter_upwards [hl,eventually_ge_atTop 20,
    log_nat.eventually_ge_atTop (log 2/(b-z))] with n hl hn hu
  intro I W K Ω _ _ _ G s R F d μ a U hI hg hd hp hs h
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨D,T,C,hc,_,hf⟩ := h.circuit (by linarith) hg (by rwa [hI]) hp hs
  rw [hI] at hc
  have ht := hl hI T C hf
  rw [Fintype.card_coe] at ht
  rw [div_le_iff₀ (sub_pos.mpr hz),mul_comm] at hu
  exact absorb hn hc hb hu ht

end

end Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
