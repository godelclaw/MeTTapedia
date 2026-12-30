import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthWidths

/-!
# A matching upper bound with an explicit additive loss in log size
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead CrossMass Concentration Real
open scoped Classical

noncomputable section

open Filter Topology

variable {m k w n : ℕ} {ε η x y z : ℝ}

def overhead (x y : ℝ) :=
  log 3 + log 2 + 2*log 4 + slope x y * log 32 + log (1/y)

def ceiling (n x y : ℝ) := (2+slope x y)*log n + overhead x y

theorem size_le (hn : 0 < n) (hx : 0 < x) (hxy : x < y) (hy : y < 1)
    (hk : k = columns n) (hm : 0 < m)
    (h : log (m:ℝ) ≤ log 2 + slope x y * log (8*k) + log (1/y)) :
    log (1+(k:ℝ)*(m*k)+k) ≤ ceiling n x y := by
  have hp := hx.trans hxy
  have hs : 0 ≤ slope x y := div_nonneg
    (log_pos ((one_lt_div hp).mpr hy)).le (log_pos ((one_lt_div hx).mpr hxy)).le
  have hc : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by unfold columns at hk;omega)
  have hd : (k:ℝ) ≤ 4*n := by exact_mod_cast (show k ≤ 4*n by unfold columns at hk;omega)
  have he : (0:ℝ) < k := by linarith
  have hu : (k:ℝ) ≤ m*k^2 := by
    exact le_trans (by nlinarith : (k:ℝ) ≤ (k:ℝ)^2)
      (le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hm))
  have hl := log_le_log (by positivity : 0 < 1+(k:ℝ)*(m*k)+k)
    (show 1+(k:ℝ)*(m*k)+k ≤ 3*m*k^2 by linarith)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow] at hl
  have ht := log_le_log he hd
  rw [log_mul (by positivity) (by positivity)] at ht
  have hv := log_le_log (show (0:ℝ) < 8*k by positivity)
    (show (8:ℝ)*k ≤ 32*n by linarith)
  rw [log_mul (by positivity : (32:ℝ) ≠ 0) (by positivity)] at hv
  unfold ceiling overhead
  push_cast at hl
  linarith only [hl,h,ht,mul_le_mul_of_nonneg_left hv hs]

/-- A monotone realization, counting all three layers. -/
def Realizes (ε η b : ℝ) (n : ℕ) :=
  ∃ (W K : Type) (_ : Fintype W) (_ : Fintype K)
    (T : W → Pins (Fin n)) (B : K → Finset W),
    mono T ∧ Computes T B ε η ∧ log (1+(Fintype.card W : ℝ)+Fintype.card K) ≤ b

theorem build (hn : 0 < n) (he : 0 < ε) (hh : 0 < η) (hg : ε+η < 1) :
    Realizes ε η (ceiling n ε (1-η)) n := by
  have hk : 0 < columns n := by unfold columns;omega
  obtain ⟨w,m,hm,hl,hu,hs⟩ := width_choice he (by linarith : ε < 1-η) (by linarith) hk
  obtain ⟨f,hf⟩ := exists_table hn hm hk (by linarith : η < 1) hl hu (enough n)
  refine ⟨_,_,inferInstance,inferInstance,terms f,layer m,positive_terms f,hf,?_⟩
  simpa only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using
    size_le hn he (by linarith : ε < 1-η) (by linarith) rfl hm hs

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
