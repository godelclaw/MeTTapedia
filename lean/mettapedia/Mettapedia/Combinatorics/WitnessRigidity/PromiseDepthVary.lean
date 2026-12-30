import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthScale

/-!
# Counting the top fan-in at shrinking half-gaps
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead CrossMass Concentration Real
open scoped Classical

noncomputable section

open Filter Topology

variable {d u : ℕ → ℝ} {a z x y g : ℝ} {n : ℕ}

def normalized (orTop unnegated : Bool) (d : ℕ → ℝ) (n : ℕ) :=
  d n * exponent orTop unnegated (leftEnd (d n)) (leftEnd (d n)) n

theorem norm_eq (orTop unnegated : Bool) (d : ℕ → ℝ) (n : ℕ) :
    normalized orTop unnegated d n =
    slack d n * log (optimum false unnegated (leftEnd (d n)) (leftEnd (d n)) n) := by
  cases orTop <;> simp only [normalized,exponent,slack,optimum_dual] <;> ring

theorem scale_lower (orTop unnegated : Bool) (hn : 0 < n)
    (hg : 0 < d n) (hr : 0 < slack d n) (hs : 8*slack d n < leftEnd (d n))
    (ht : 4 ≤ (slack d n)^2*n) :
    min 1 (scaled d n) ≤ normalized orTop unnegated d n := by
  have he : 0 < leftEnd (d n) := by linarith
  have hh : leftEnd (d n)+leftEnd (d n) < 1 := by unfold leftEnd;linarith
  obtain ⟨W,K,iW,iK,T,B,_,hb,hc⟩ := attained (unnegated := unnegated) hn he he hh
  change Computes T B (leftEnd (d n)) (leftEnd (d n)) at hb
  obtain ⟨hK,hW⟩ := nonempty hb he.le he.le
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hk : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hw : (0:ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  rw [norm_eq,← hc]
  push_cast
  by_cases h : 1 ≤ slack d n * log (Fintype.card K)
  · apply (min_le_left _ _).trans
    exact h.trans (mul_le_mul_of_nonneg_left (log_le_log hk (by linarith)) hr.le)
  have hu : 1 ≤ 2/slack d n := by rw [le_div_iff₀ hr];linarith
  have hv : log (Fintype.card K/slack d n) ≤ 2/slack d n := by
    have hu := (lt_div_iff₀ hr).mpr (show log (Fintype.card K)*slack d n < 1 by linarith)
    have hl := log_le_sub_one_of_pos (show 0 < 1/slack d n by positivity)
    rw [log_div one_ne_zero hr.ne',log_one] at hl
    rw [log_div hk.ne' hr.ne',show 2/slack d n = 1/slack d n + 1/slack d n by ring]
    linarith
  have hl := logarithmic hb hr hs hs hh.le (by rwa [Fintype.card_fin]) hu hv
  rw [Fintype.card_fin] at hl
  apply (min_le_right _ _).trans
  exact mul_le_mul_of_nonneg_left (hl.trans (log_le_log hw (by linarith))) hr.le

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
