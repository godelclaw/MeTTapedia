/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.Analysis.DyadicRootAveraging
import Mathlib.Tactic.GCongr

/-!
# A rational lower bound for principal dyadic averaging

Four successive principal square roots give a squared normalized filter
bound of two fifths, uniformly in the entire compatible unit sequence and
finite depth. The remaining tail uses the existing telescoping bound;
no independent lower bound is compounded through depth. All arithmetic
in the four-root certificate is rational.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Finset
open scoped Classical
namespace Mettapedia.Analysis.DyadicRootAveraging

lemma filter_sq_shift (z : ℕ → ℂ) (hunit : ∀ k,‖z k‖=1) (k J : ℕ) :
    ‖filter (fun l=>z (l+k)) (J+1)‖^2 =
      meanSquare (z (k+1))*‖filter (fun l=>z (l+(k+1))) J‖^2 := by
  rw [filter_succ_shift,norm_mul,mul_pow,norm_mean_sq (hunit (1+k))]
  simp only [Nat.add_assoc,Nat.add_comm 1 k]

/-- A four-root certificate sharpens the lower bound without a depth loss. -/
theorem filter_sq_lower_two_fifths (J : ℕ) (z : ℕ → ℂ)
    (hunit : ∀ k,‖z k‖=1) (hsquare : ∀ k,z (k+1)^2=z k)
    (hprincipal : ∀ k,0≤(z (k+1)).re) : (2/5:ℝ)≤‖filter z J‖^2 := by
  have ha1 : (1/2:ℝ)≤meanSquare (z 1) := meanSquare_ge_half (hprincipal 0)
  have hs2 : (z 2).re^2=meanSquare (z 1) := by rw [←hsquare 1,meanSquare_square (hunit 2)]
  have hr2 : (707/1000:ℝ)≤(z 2).re := by nlinarith [hprincipal 1]
  have ha2 : (1707/2000:ℝ)≤meanSquare (z 2) := by dsimp only [meanSquare];linarith
  have hs3 : (z 3).re^2=meanSquare (z 2) := by rw [←hsquare 2,meanSquare_square (hunit 3)]
  have hr3 : (923/1000:ℝ)≤(z 3).re := by nlinarith [hprincipal 2]
  have ha3 : (1923/2000:ℝ)≤meanSquare (z 3) := by dsimp only [meanSquare];linarith
  have hs4 : (z 4).re^2=meanSquare (z 3) := by rw [←hsquare 3,meanSquare_square (hunit 4)]
  have hr4 : (49/50:ℝ)≤(z 4).re := by nlinarith [hprincipal 3]
  have ha4 : (99/100:ℝ)≤meanSquare (z 4) := by dsimp only [meanSquare];linarith
  have he (k N : ℕ) := filter_sq_shift z hunit k N
  have hz (k : ℕ) : ‖filter (fun l=>z (l+k)) 0‖^2=1 := by simp [filter_zero]
  have h0 (N : ℕ) : ‖filter z N‖^2=‖filter (fun l=>z (l+0)) N‖^2 := by simp
  rw [h0]
  rcases J with _|J
  · norm_num [filter_zero]
  rw [he 0]
  rcases J with _|J
  · norm_num only [hz,mul_one];exact (by norm_num : (2/5:ℝ)≤1/2).trans ha1
  rw [he 1]
  rcases J with _|J
  · rw [hz,mul_one]
    calc
      _≤(1/2:ℝ)*(1707/2000) := by norm_num
      _≤_ := mul_le_mul ha1 ha2 (by norm_num) (by linarith)
  rw [he 2]
  rcases J with _|J
  · rw [hz,mul_one]
    calc
      _≤(1/2:ℝ)*((1707/2000)*(1923/2000)) := by norm_num
      _≤_ := by gcongr
  rw [he 3]
  have ht : meanSquare (z 4)≤‖filter (fun l=>z (l+4)) J‖^2 :=
    filter_sq_lower J (fun l=>z (l+4)) (fun l=>hunit (l+4))
      (fun l=>by simpa only [Nat.add_assoc,Nat.add_comm 1 4] using hsquare (l+4))
      (fun l=>by simpa only [Nat.add_assoc,Nat.add_comm 1 4] using hprincipal (l+4))
  calc
    _≤(1/2:ℝ)*((1707/2000)*((1923/2000)*((99/100)*(99/100)))) := by norm_num
    _≤_ := by gcongr;exact ha4.trans ht

end Mettapedia.Analysis.DyadicRootAveraging

