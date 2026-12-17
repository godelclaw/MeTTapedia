import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Propagation of directional separation through positive rows

A finite list of unit vectors is updated by positive combinations followed
by normalization, with errors measured before normalization. If the rows
are almost perpendicular to a fixed direction, separation along that
direction propagates in a cone. No positive lower bound on the radii of
the combinations is needed. A second near cancellation therefore confines
one perturbed initial coordinate to a short interval.
-/

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace
open Finset

namespace Mettapedia.Analysis.PositiveDirectionUpdate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {w : E}

private lemma projected (hw : ‖w‖ = 1) (z : E) : |⟪w,z⟫| ≤ ‖z‖ := by
  simpa only [hw, one_mul] using abs_real_inner_le_norm w z

/-- Two normalized rows with small absolute errors in their difference.
The large incoming projection forces a nonzero radius in the first row. -/
theorem one {u v z : E} {r s B ε : ℝ} (hw : ‖w‖ = 1)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hr : 0 ≤ r) (hr' : r ≤ 16) (hs : 0 ≤ s)
    (hB : 1 ≤ B) (ha : B * |⟪w,v⟫| ≤ 1 / 4)
    (hcone : ‖z‖ ≤ B * ⟪w,z⟫) (hε : 0 ≤ ε)
    (hbig : 16 * ε < ⟪w,z⟫)
    (herr : ‖(r • u - s • v) - z‖ ≤ 2 * ε) :
    ⟪w,z⟫ ≤ 32 * ⟪w,u-v⟫ ∧ ‖u-v‖ ≤ (8 * B) * ⟪w,u-v⟫ := by
  have hp : 0 < ⟪w,z⟫ := by linarith
  have hab : |⟪w,v⟫| ≤ 1 := by simpa only [hv] using projected hw v
  have hlen : ‖r • u - s • v‖ ≤ B * ⟪w,z⟫ + 2 * ε :=
    (norm_le_norm_sub_add _ z).trans (by linarith)
  have hd : |r-s| ≤ B * ⟪w,z⟫ + 2 * ε := by
    have h := (abs_norm_sub_norm_le (r • u) (s • v)).trans hlen
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, abs_of_nonneg hs,
      hu, hv, mul_one] using h
  have hsize : r * ‖u-v‖ ≤ 2 * (B * ⟪w,z⟫ + 2 * ε) := by
    rw [← show ‖r • (u-v)‖ = r * ‖u-v‖ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr],
      smul_sub, show r • u - r • v = (r • u - s • v) - (r-s) • v by
        rw [sub_smul]; abel]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, hv, mul_one]
    linarith
  have hangle : (r-s) * ⟪w,v⟫ ≤ ⟪w,z⟫ / 4 + 2 * ε := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right hd (abs_nonneg _)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right ha hp.le,
      mul_le_mul_of_nonneg_left hab hε]
  have hpos : ⟪w,z⟫ ≤ 2 * (r * ⟪w,u-v⟫) := by
    have h := (abs_le.mp ((projected hw _).trans herr)).1
    rw [inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right] at h
    rw [inner_sub_right]
    linarith only [h, hangle, hbig]
  have hrp : 0 < r * ⟪w,u-v⟫ := by linarith
  have hr1 : 0 < r := by
    rcases hr.eq_or_lt with he | he
    · rw [← he, zero_mul] at hrp; exact (lt_irrefl _ hrp).elim
    · exact he
  have ht := pos_of_mul_pos_right hrp hr
  constructor
  · linarith only [hpos, mul_le_mul_of_nonneg_right hr' ht.le]
  · apply (mul_le_mul_iff_right₀ hr1).mp
    linarith only [hsize, mul_le_mul_of_nonneg_left hpos (show 0 ≤ B by linarith),
      mul_le_mul_of_nonneg_right hB hp.le, hbig, hε, hp]

variable {ι : Type*} [Fintype ι]

def row (c : ι → ℝ) (v : ι → E) := ∑ i, c i • v i

theorem positive_row {B : ℝ} {v : ι → E} {c : ι → ℝ} {p : ι}
    (hc : ∀ i, 0 ≤ c i) (hp : 1 ≤ c p)
    (hv : ∀ i, 0 ≤ ⟪w,v i⟫)
    (hB : ∀ i, ‖v i‖ ≤ B * ⟪w,v i⟫) :
    ⟪w,v p⟫ ≤ ⟪w,row c v⟫ ∧ ‖row c v‖ ≤ B * ⟪w,row c v⟫ := by
  unfold row
  simp only [inner_sum, real_inner_smul_right]
  constructor
  · exact (le_mul_of_one_le_left (hv p) hp).trans
      (single_le_sum (f := fun i => c i * ⟪w,v i⟫)
        (fun i _ => mul_nonneg (hc i) (hv i)) (mem_univ p))
  · rw [Finset.mul_sum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc i), mul_left_comm B]
    exact mul_le_mul_of_nonneg_left (hB i) (hc i)

/-- Quantitative bound on a one-coordinate fiber of a near cancellation.
Here X and Y are two possible continuations. Their row errors may be
unrelated. Only Y needs to stay near the specified perpendicular plane. -/
theorem diameter {N : ℕ} {p : ι} {ε : ℝ}
    (C : ℕ → ι → ι → ℝ) (X Y : ℕ → ι → E) (r s : ℕ → ι → ℝ)
    (hw : ‖w‖ = 1) (hε : 0 ≤ ε)
    (hc : ∀ n < N, ∀ i j, 0 ≤ C n i j)
    (hp : ∀ n < N, ∀ i, 1 ≤ C n i p)
    (hu : ∀ n < N, ∀ i, ‖X (n+1) i‖ = 1 ∧ ‖Y (n+1) i‖ = 1)
    (hr : ∀ n < N, ∀ i, 0 ≤ r n i ∧ r n i ≤ 16 ∧ 0 ≤ s n i)
    (ha : ∀ n < N, ∀ i, 2 * 8 ^ n * |⟪w,Y (n+1) i⟫| ≤ 1 / 4)
    (herr : ∀ n < N, ∀ i, ‖(r n i • X (n+1) i - s n i • Y (n+1) i) -
      row (C n i) (X n - Y n)‖ ≤ 2 * ε)
    (hinit : ∀ i, i ≠ p → X 0 i = Y 0 i)
    (hchord : ‖X 0 p - Y 0 p‖ ≤ 2 * ⟪w,X 0 p - Y 0 p⟫)
    {c : ι → ℝ} (hfinal : ∀ i, 0 ≤ c i) (hfp : 1 ≤ c p)
    (hsmall : ‖row c (X N - Y N)‖ ≤ 2 * ε) :
    ⟪w,X 0 p - Y 0 p⟫ ≤ 32 ^ N * (16 * ε) := by
  by_contra! h
  let v (n : ℕ) := X n - Y n
  let y (n : ℕ) := ⟪w,v n p⟫
  change 32 ^ N * (16 * ε) < y 0 at h
  have aux : ∀ n ≤ N, y 0 ≤ 32 ^ n * y n ∧
      ∀ i, 0 ≤ ⟪w,v n i⟫ ∧ ‖v n i‖ ≤ 2 * 8 ^ n * ⟪w,v n i⟫ := by
    intro n hn
    induction n with
    | zero =>
      refine ⟨by simp, fun i => ?_⟩
      by_cases hi : i = p
      · subst i
        change 0 ≤ y 0 ∧ _
        exact ⟨by exact le_trans (by positivity) h.le, by simpa [v] using hchord⟩
      · simp [v, hinit i hi]
    | succ n ih =>
      have hn' : n < N := hn
      obtain ⟨hl, hv⟩ := ih hn'.le
      have hy : 16 * ε < y n := by
        apply (mul_lt_mul_iff_right₀ (show (0:ℝ) < 32 ^ n by positivity)).mp
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 32) hn'.le) (by positivity))
          (lt_of_lt_of_le h hl)
      have step (i : ι) : y n ≤ 32 * ⟪w,v (n+1) i⟫ ∧
          ‖v (n+1) i‖ ≤ 8 * (2 * 8 ^ n) * ⟪w,v (n+1) i⟫ := by
        obtain ⟨hle, hrow⟩ := positive_row (hc n hn' i) (hp n hn' i)
          (fun j => (hv j).1) (fun j => (hv j).2)
        obtain ⟨hx, hxy⟩ := hu n hn' i
        obtain ⟨hr1, hr2, hs⟩ := hr n hn' i
        have hB : (1:ℝ) ≤ 2 * 8 ^ n :=
          one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
        obtain ⟨h1, h2⟩ := one hw hx hxy hr1 hr2 hs hB (ha n hn' i)
          hrow hε (lt_of_lt_of_le hy hle) (herr n hn' i)
        exact ⟨hle.trans h1, h2⟩
      constructor
      · rw [pow_succ, mul_assoc]
        exact hl.trans (mul_le_mul_of_nonneg_left (step p).1 (by positivity))
      · intro i
        obtain ⟨h1, h2⟩ := step i
        refine ⟨by linarith only [hy, hε, h1], ?_⟩
        rw [pow_succ, show (2:ℝ) * (8 ^ n * 8) = 8 * (2 * 8 ^ n) by ring]
        exact h2
  obtain ⟨hl, hv⟩ := aux N le_rfl
  have hle := (positive_row hfinal hfp (fun j => (hv j).1) (fun j => (hv j).2)).1
  have hbound : y N ≤ 16 * ε :=
    hle.trans ((le_abs_self _).trans ((projected hw _).trans (hsmall.trans (by linarith))))
  exact h.not_ge (hl.trans (mul_le_mul_of_nonneg_left hbound (by positivity)))

end Mettapedia.Analysis.PositiveDirectionUpdate
