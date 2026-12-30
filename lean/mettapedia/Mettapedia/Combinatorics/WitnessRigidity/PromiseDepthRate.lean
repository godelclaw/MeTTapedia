import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthCutoff

/-!
# An explicit logarithmic lower bound with arbitrary input thresholds
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead CrossMass Concentration Real
open scoped Classical

noncomputable section

variable {I W K : Type*} {s q t : Pins I} {x : Bits I} {i : I} {b : Bool}

variable [Fintype I] [DecidableEq I]

variable {p : ℝ} {C : Finset W} {T : W → Pins I} {w d l : ℕ}

variable {B : K → Finset W} {k : K} {A H : ℝ}

variable [Fintype K] {R U : ℝ}

variable [Fintype W] {a c r δ α β : ℝ}

variable {ε η z n x y : ℝ}

def bound (n x y δ U : ℝ) :=
  2*log n + slope x y * (log n - log (2*U/δ)) -
    log (8*U/δ^3) - log (1/y)

theorem extract {m : ℝ} (hn : 0 < n) (hm : 0 < m) (hy : 0 < y)
    (hu : 0 < U) (hd : 0 < δ)
    (h : (1/y)^w * δ^3 * n^2 ≤ 8*U*m)
    (hs : slope x y * (log n - log (2*U/δ)) ≤ (w+1:ℝ)*log (1/y)) :
    bound n x y δ U ≤ log m := by
  have he := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) hm.ne',log_pow,log_pow,log_pow] at he
  unfold bound
  rw [log_div (by positivity : 8*U ≠ 0) (by positivity),log_pow]
  push_cast at he ⊢
  linarith only [hs,he]

/-- Every bottom term is charged once regardless of fan-out.
The top fan-in K enters through a logarithmic allowance U. -/
theorem logarithmic [Nonempty W] [Nonempty I] [Nonempty K] (hg : Computes T B ε η)
    (hd : 0 < δ) (he : 8*δ < ε) (hh : 8*δ < η) (heh : ε+η ≤ 1)
    (hn : 4 ≤ δ^2*Fintype.card I) (hu : 1 ≤ U)
    (hk : log (Fintype.card K / δ) ≤ U) :
    bound (Fintype.card I) (ε-8*δ) (1-η+8*δ) δ U ≤ log (Fintype.card W) := by
  have hi : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hz : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  obtain ⟨hc,_⟩ := spare hd he (by linarith) hn hi
  obtain ⟨w,hs,hw⟩ := cutoff (sub_pos.mpr he) (y := 1-η+8*δ) (by linarith)
    (by linarith) hz hd hi hu hk hc
  have hk' : log (Fintype.card K) ≤ U := by
    apply le_trans _ hk
    exact log_le_log hz (le_div_iff₀ hd |>.mpr (mul_le_of_le_one_right hz.le (by linarith)))
  have ht := shifted hg hd he hh heh hn hu hk' hs
  exact extract hi (by exact_mod_cast Fintype.card_pos) (by linarith)
    (by linarith) hd ht hw

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
