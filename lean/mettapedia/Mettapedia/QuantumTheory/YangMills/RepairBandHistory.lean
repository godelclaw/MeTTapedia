import Mettapedia.QuantumTheory.YangMills.RepairBand

/-!
# Curvature occupation along histories with bounded runs between tests

The windows are arbitrary at every time. The incoming charge includes
only the parents outside the preceding window, with the original field
there. The noise is evaluated at the prediction actually used. Couplings
may drop by any factor. Fixed bands of plain and thermally scaled chords
are both included.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme

open CenteredConnectors CenteredWords SU2CenteredBlock CenteredTileBound
open CenteredTileBound.Exchange
open CenteredTileBound.Excess (Layer)
open SU2WilsonBlockPilot (SU2)

variable {a b s t : ℝ} {k : ℕ}

private theorem energy_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hs : 0 ≤ s)
    (hst : s ≤ t) : bandEnergy s x ≤ bandEnergy t y := by
  have he : excess t y ≤ excess s x + (y-x) := by
    refine max_le ?_ ?_
    · linarith only [hst,show x-s ≤ excess s x from le_max_left _ _]
    · exact add_nonneg (le_max_right _ _) (sub_nonneg.mpr hxy)
  have he' := pow_le_pow_left₀ (show 0 ≤ excess t y from le_max_right _ _) he 2
  have hm := mul_le_mul_of_nonneg_right (SquareTest.tail_le hs hx) (sub_nonneg.mpr hxy)
  unfold bandEnergy
  nlinarith only [he',hm,pow_le_pow_left₀ hx hxy 2]

private theorem energy_scale (ha : 0 ≤ a) (s x : ℝ) :
    bandEnergy (Real.sqrt a * s) (Real.sqrt a * x) = a * bandEnergy s x := by
  have he : excess (Real.sqrt a * s) (Real.sqrt a * x) = Real.sqrt a * excess s x := by
    unfold excess
    rw [mul_max_of_nonneg _ _ (Real.sqrt_nonneg _),mul_sub,mul_zero]
  unfold bandEnergy
  rw [he,mul_pow,mul_pow,Real.sq_sqrt ha]
  ring

theorem weighted_energy (ha : 0 ≤ a) (hab : a ≤ b) (hs : 0 ≤ s)
    (hst : Real.sqrt a * s ≤ Real.sqrt b * t) {x : ℝ} (hx : 0 ≤ x) :
    a * bandEnergy s x ≤ b * bandEnergy t x := by
  rw [← energy_scale ha,← energy_scale (ha.trans hab)]
  exact energy_mono (mul_nonneg (Real.sqrt_nonneg _) hx)
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hab) hx)
    (mul_nonneg (Real.sqrt_nonneg _) hs) hst

variable (D : Scheme k) {m i j : ℕ}

def amount (m j : ℕ) (t : ℝ) (x : Layer) :=
  let := x.positive
  D.level m j t x.U x.sites

def chargeAt (t : ℝ) (x : Layer) := occupation (4*t) x.U x.sites

theorem amount_mono (m j : ℕ) (x : Layer) (ha : 0 ≤ a) (hab : a ≤ b) (hs : 0 ≤ s)
    (hst : Real.sqrt a * s ≤ Real.sqrt b * t) :
    a * D.amount m j s x ≤ b * D.amount m j t x := by
  let := x.positive
  unfold amount level
  rw [mul_add,mul_add,mul_add b,mul_add b]
  refine add_le_add (add_le_add ?_ (mul_le_mul_of_nonneg_right hab
    (mul_nonneg (D.carry_nn _) (faces_nn _ _ _)))) (mul_le_mul_of_nonneg_right hab
      (mul_nonneg (D.multiplier_nn _) (budget_nn _ _ _ _)))
  simp only [potential,mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    weighted_energy ha hab hs hst (front_nn _ _ _ _)

/-- The indices are the counters at the input and output and the two
real charges are the entering squares and realized discrepancy. -/
inductive BandMove : ℕ → ℕ → Layer → Layer → ℝ → ℝ → Prop where
  | ordinary {n : Axis → ℕ} (a : ∀ i, NeZero (n i)) (b : ∀ i, NeZero (dilate k n i))
      (I : Finset (Box (dilate k n))) (G : Finset (Box n))
      (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2) (j : ℕ) :
      BandMove (j+1) j ⟨_,b,U,I⟩ ⟨_,a,V,G⟩
        (faces U (D.incoming G false \ I) 2) (patchNoise k n U V G)
  | repair {n : Axis → ℕ} (a : ∀ i, NeZero (n i)) (b : ∀ i, NeZero (dilate k n i))
      (I : Finset (Box (dilate k n))) (G : Finset (Box n))
      (hn : ∀ i, 2*D.m < dilate k n i)
      (choice : Test.Draw (dilate k n)) (A : Box (dilate k n) → Bool)
      (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2)
      (hp : D.T.prob U A ≠ 0) (j : ℕ) :
      BandMove 0 j ⟨_,b,U,I⟩ ⟨_,a,V,G⟩
        (faces U (D.incoming G true \ I) 2) (patchNoise k n (D.replaced choice A U) V G)

theorem advance {x y : Layer} {E N : ℝ} (h : D.BandMove i j x y E N)
    (hj : j ≤ m) (ht : 0 ≤ t) :
    D.amount m j t y + chargeAt t y ≤
      D.amount m i t x + D.scalePrice m * E + D.drawPrice m * N := by
  cases h with
  | ordinary ha hb I G U V _ =>
    let := ha
    let := hb
    exact D.ordinary_band I G hj ht U V
  | repair ha hb I G hn choice A U V hp _ =>
    let := ha
    let := hb
    exact D.repaired_band I G hj ht hn choice A U V hp

theorem enter_bound (x : Layer) (t : ℝ) :
    chargeAt t x ≤ squared x / 4 := by
  simp only [chargeAt,occupation,squared,faces,sum_div]
  refine sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => ?_
  unfold bandCharge
  split <;> [exact le_rfl; positivity]

/-- Every square in the band contributes one quarter of its weighted
quadratic energy, at every time including the first and the last.
The constants depend only on the scheme and the counter bound m. -/
theorem band_history {X : ℕ → Layer} {E N B T : ℕ → ℝ} {a : ℕ → ℕ}
    (h : ∀ i < j, D.BandMove (a i) (a (i+1)) (X i) (X (i+1)) (E i) (N i))
    (ha : ∀ i ≤ j, a i ≤ m) (hb : ∀ i, 0 ≤ B i) (hm : Antitone B)
    (ht : ∀ i, 0 ≤ T i) (hs : Antitone fun i => Real.sqrt (B i) * T i) :
    (∑ i ∈ range (j+1), B i * chargeAt (T i) (X i)) ≤
      (D.scalePrice m + 1/4) * (B 0 * squared (X 0)) +
      ∑ i ∈ range j, B (i+1) * (D.scalePrice m * E i + D.drawPrice m * N i) := by
  let L (i : ℕ) := B i * D.amount m (a i) (T i) (X i)
  let R (i : ℕ) := B (i+1) * (D.scalePrice m * E i + D.drawPrice m * N i)
  let A (i : ℕ) := B i * chargeAt (T i) (X i)
  have he (i : ℕ) (hi : i ∈ range j) : A (i+1) ≤ L i - L (i+1) + R i := by
    have hu := mem_range.mp hi
    have hx := D.advance (h i hu) (ha _ hu) (ht (i+1))
    have hv := D.amount_mono m (a i) (X i) (hb (i+1)) (hm (Nat.le_succ i))
      (ht (i+1)) (hs (Nat.le_succ i))
    unfold A L R
    linarith only [hv,mul_le_mul_of_nonneg_left hx (hb (i+1))]
  have hh := sum_le_sum he
  rw [sum_add_distrib,sum_range_sub'] at hh
  have hn : 0 ≤ L j := by
    let := (X j).positive
    exact mul_nonneg (hb _) (D.level_nn _ _ _ (ht _) _)
  have hi : L 0 ≤ B 0 * (D.scalePrice m * squared (X 0)) := by
    let := (X 0).positive
    exact mul_le_mul_of_nonneg_left
      (D.level_upper _ ((ha 0 (Nat.zero_le _)).trans (Nat.le_succ _)) (ht _) _) (hb _)
  change ∑ i ∈ range (j+1), A i ≤ _ + ∑ i ∈ range j, R i
  rw [sum_range_succ']
  have hz : A 0 ≤ B 0 * (squared (X 0)/4) :=
    mul_le_mul_of_nonneg_left (enter_bound _ _) (hb _)
  linarith only [hh,hn,hi,hz]

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme
