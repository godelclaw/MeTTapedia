import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthFinite

/-!
# Symmetric slack for two possibly different Hamming thresholds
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

/-- Low inputs have weight at most εn, high inputs at least (1−η)n. -/
def Computes (T : W → Pins I) (B : K → Finset W) (ε η : ℝ) :=
  Gap T B (ε*Fintype.card I) (η*Fintype.card I)

theorem shift_price (hd : 0 < δ) (he : 8*δ < η) (hh : η < 1) :
    Tariff (η-6*δ) δ (1/(1-η+8*δ)) (1+δ) := by
  have hn : 0 < 1-η+8*δ := by linarith
  have hx : 1-η+8*δ ≤ 1 := by linarith
  refine ⟨by linarith,hd.le,by linarith,(one_le_div hn).mpr hx,by linarith,?_,?_⟩
  · rw [← le_sub_iff_add_le,div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ hn]
    nlinarith only [mul_le_mul_of_nonneg_right hx hd.le,hd,sq_nonneg δ]
  nlinarith only [mul_le_mul_of_nonneg_right hx hd.le,sq_nonneg δ]

theorem spare (hd : 0 < δ) (he : 8*δ < ε) (hh : ε ≤ 1)
    (hn : 4 ≤ δ^2*n) (hn' : 0 < n) :
    δ*n ≤ 2*(⌊δ*n⌋₊ : ℝ) ∧ (⌊δ*n⌋₊ : ℝ) ≤ δ*n := by
  have ht := Nat.lt_floor_add_one (δ*n)
  have hp := mul_le_mul_of_nonneg_right (show δ^2 ≤ δ by nlinarith) hn'.le
  exact ⟨by linarith,Nat.floor_le (by positivity)⟩

theorem input_slack (hd : 0 < δ) (hn : 0 < n) (hp : 0 ≤ p)
    (ht : p*(1-η+8*δ) ≤ ε-8*δ) (hy : y ≤ δ) :
    (δ+δ)*n + δ*n + (1-(η-6*δ)+δ)*n*p + n*y < ε*n := by
  linarith only [mul_le_mul_of_nonneg_left ht hn.le,mul_le_mul_of_nonneg_left hy hn.le,
    mul_pos hd hn,mul_nonneg (mul_pos hd hn).le hp]

theorem shifted [Nonempty W] [Nonempty I] (hg : Computes T B ε η)
    (hd : 0 < δ) (he : 8*δ < ε) (hh : 8*δ < η) (heh : ε+η ≤ 1)
    (hn : 4 ≤ δ^2*Fintype.card I) (hu : 1 ≤ U) (hk : log (Fintype.card K) ≤ U)
    (hs : (Fintype.card K : ℝ) *
      (1-((ε-8*δ)/(1-η+8*δ))^w)^⌊δ * Fintype.card I⌋₊ ≤ δ) :
    (1/(1-η+8*δ))^w * δ^3 * (Fintype.card I : ℝ)^2 ≤ 8*U*Fintype.card W := by
  have hi : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hz : 0 < 1-η+8*δ := by linarith
  let p := (ε-8*δ)/(1-η+8*δ)
  have hp : 0 ≤ p := div_nonneg (by linarith) hz.le
  have hp' : p ≤ 1 := (div_le_one hz).mpr (by linarith)
  have ht : p*(1-η+8*δ) ≤ ε-8*δ := (div_mul_cancel₀ _ hz.ne').le
  obtain ⟨hc,hl⟩ := spare hd he (by linarith) hn hi
  have hu' := input_slack hd hi hp ht hs
  have ha := shift_price hd hh (by linarith)
  have hu'' := finite (l := ⌊δ*Fintype.card I⌋₊) hg ha hd hn hd.le
    (mul_pos hd hi).le hu hk hp hp' (mul_le_of_le_one_left hi.le (by linarith))
    (by linarith only [hl,mul_pos hd hi]) hu'
  have := mul_le_mul_of_nonneg_left hc
    (by positivity : 0 ≤ (1/(1-η+8*δ))^w*δ*(δ*Fintype.card I))
  linarith only [hu'',this]

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
