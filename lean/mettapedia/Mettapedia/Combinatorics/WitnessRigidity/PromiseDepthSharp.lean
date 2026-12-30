import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthOptimum

/-!
# The exact polynomial exponent of signed and monotone promise majority
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead CrossMass Concentration Real
open scoped Classical

noncomputable section

open Filter Topology

variable {n h : ℕ} {ε η z : ℝ} {unnegated : Bool}

def exponent (orTop unnegated : Bool) (ε η : ℝ) (n : ℕ) :=
  log (optimum orTop unnegated ε η n) / log n

theorem andTop_limit (he : 0 < ε) (hh : 0 < η) (hg : ε+η < 1)
    (unnegated : Bool) :
    Tendsto (exponent false unnegated ε η) atTop (𝓝 (2+slope ε (1-η))) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨z,haz,hz⟩ := exists_between ha
    filter_upwards [eventual_lower he hh hg hz,eventually_gt_atTop 1] with n hl hn
    have hu := lower_size (unnegated := unnegated) (by omega) he hh hg hl
    have hn' := log_pos (show (1:ℝ) < n by exact_mod_cast hn)
    exact haz.trans_le ((le_div_iff₀ hn').mpr hu)
  intro b hb
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs := ht.eventually_gt_atTop (overhead ε (1-η)/(b-(2+slope ε (1-η))))
  filter_upwards [hs,eventually_gt_atTop 1] with n hu hn
  have hn' := log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  have hc := (div_lt_iff₀ (sub_pos.mpr hb)).mp hu
  change overhead ε (1-η) < log n * _ at hc
  apply (div_lt_iff₀ hn').mpr
  apply (upper_size (by omega) he hh hg).trans_lt
  unfold ceiling
  linarith only [hc]

theorem orTop_limit (he : 0 < ε) (hh : 0 < η) (hg : ε+η < 1)
    (unnegated : Bool) :
    Tendsto (exponent true unnegated ε η) atTop (𝓝 (2+slope η (1-ε))) := by
  have hs : exponent true unnegated ε η = exponent false unnegated η ε := by
    funext n
    rw [exponent,exponent,optimum_dual]
  rw [hs]
  exact andTop_limit hh he (by linarith) unnegated

/-- On symmetric thresholds both polarities have exactly the same
size at each n. The leading exponent is independent of literal signs. -/
theorem sharp (he : 0 < ε) (hg : ε < 1/2) (orTop unnegated : Bool) :
    Tendsto (exponent orTop unnegated ε ε) atTop
      (𝓝 (2+log (1/(1-ε))/log ((1-ε)/ε))) := by
  cases orTop
  · exact andTop_limit he he (by linarith) unnegated
  exact orTop_limit he he (by linarith) unnegated

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
