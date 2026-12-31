import Mettapedia.Analysis.StableCorrection
import Mettapedia.QuantumTheory.YangMills.CouplingScale

/-!
# A physical scale estimate on any segment of a running coupling

The first shift may depend on the state through a finite difference.
After adding that finite part, the next coefficient still depends on
the state, which follows a perturbed contracting dynamics. We remove
this dependence by a converging series. The final estimate for the scale
requires only the two endpoint finite parts and the limiting coefficient.
The analytic estimates on one integration group remain hypotheses.
-/

set_option autoImplicit false
noncomputable section

open Finset Real Mettapedia.Analysis.StableCorrection

namespace Mettapedia.QuantumTheory.YangMills.CouplingDrift

/-- Finite-part clock with the logarithm in the original coupling. -/
def clock (c x u : ℝ) : ℝ := x + u + c * log x

/-- Auxiliary correction including the change of logarithmic coordinate. -/
def adjusted (c x u w : ℝ) : ℝ := clock c x u + (w + c * u) / x

variable {a d M x y u v w z χ D J P L σ : ℝ}

/-- Identity before any absolute values are taken. -/
lemma balance (A : ℝ) (hd : 0 < d) :
    let c := χ / d
    let e := x + u - (y + v) - d + A / x
    adjusted c x u w - adjusted c y v z - d =
      (1 + c / x) * e + c * (log x - log y - (x - y) / x) +
        (w - (A - χ) - z) / x - c * A / (x * x) - (z + c * v) * (1 / y - 1 / x) := by
  dsimp only [adjusted, clock]
  have hc : χ / d * d = χ := div_mul_cancel₀ _ hd.ne'
  linear_combination (1/x) * hc

lemma estimate_step {A : ℝ} (hd : 0 < d) (hy : 0 < y)
    (hx : 1 ≤ x) (h : y ≤ x) (hu : x - y ≤ M)
    (he : |x + u - (y + v) - d + A / x| ≤ D)
    (hs : |w - (A - χ) - z| ≤ J / x)
    (hA : |A| ≤ L) (hz : |z + χ/d * v| ≤ P) :
    let c := χ / d
    |adjusted c x u w - adjusted c y v z - d| ≤
      (1 + |c|) * D + (J + |c| * L) * (1 / (x * x)) +
        (|c| * M + P) * (1 / y - 1 / x) := by
  let c := χ / d
  let e := x + u - (y + v) - d + A / x
  have hp := hy.trans_le h
  have hδ : 0 ≤ 1 / y - 1 / x := sub_nonneg.mpr (one_div_le_one_div_of_le hy h)
  have he' : |(1 + c / x) * e| ≤ (1 + |c|) * D := by
    rw [abs_mul]
    refine mul_le_mul ?_ he (abs_nonneg _) (by positivity)
    apply (abs_add_le _ _).trans
    rw [abs_one, abs_div, abs_of_pos hp]
    exact add_le_add le_rfl (div_le_self (abs_nonneg _) hx)
  have hlog : |c * (log x - log y - (x - y) / x)| ≤ |c| * M * (1 / y - 1 / x) := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((log_cost hy h).trans
      (mul_le_mul_of_nonneg_right hu hδ)) (abs_nonneg _)
  have hJ : |(w - (A - χ) - z) / x| ≤ J * (1 / (x * x)) := by
    rw [abs_div, abs_of_pos hp, ← mul_div_assoc, mul_one]
    exact (div_le_div_of_nonneg_right hs hp.le).trans_eq (by ring)
  have hL : |c * A / (x * x)| ≤ |c| * L * (1 / (x * x)) := by
    rw [abs_div, abs_of_pos (mul_pos hp hp), abs_mul, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA (abs_nonneg _)) (by positivity)
  have hP : |(z + c * v) * (1 / y - 1 / x)| ≤ P * (1 / y - 1 / x) := by
    rw [abs_mul, abs_of_nonneg hδ]
    exact mul_le_mul_of_nonneg_right hz hδ
  dsimp only
  rw [balance A hd]
  refine (abs_sub _ _).trans ((add_le_add
    ((abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add he' hlog)) hJ)) hL)) hP).trans_eq ?_)
  dsimp [c]
  ring

/-- Total error for a segment whose final coupling is `t`.
In particular the bound is independent of the starting value and the
length of the segment. -/
def clockError (a M c σ D J L P t : ℝ) :=
  (1 + |c|) * D * (1 / (t ^ σ) / (σ * a)) +
    (J + |c| * L) * (1 / t / a) + (|c| * M + 3 * P) * (1 / t)

variable {B F W A : ℕ → ℝ} {n : ℕ}

theorem segment (hd : 0 < d) (ha : 0 < a) (hσ : 0 < σ)
    (hD : 0 ≤ D) (hJ : 0 ≤ J) (hL : 0 ≤ L) (hP : 0 ≤ P) (hM : 0 ≤ M)
    (hp : ∀ i ≤ n, 1 ≤ B i)
    (h : ∀ i < n, a ≤ B i - B (i+1)) (hu : ∀ i < n, B i - B (i+1) ≤ M)
    (he : ∀ i < n, |B i + F i - (B (i+1) + F (i+1)) - d + A i / B i| ≤
      D * (1 / (B i * B i ^ σ)))
    (hs : ∀ i < n, |W i - (A i - χ) - W (i+1)| ≤ J / B i)
    (hA : ∀ i < n, |A i| ≤ L) (hz : ∀ i ≤ n, |W i + χ/d * F i| ≤ P) :
    |clock (χ/d) (B 0) (F 0) - clock (χ/d) (B n) (F n) - n*d| ≤
      clockError a M (χ/d) σ D J L P (B n) := by
  let c := χ / d
  let Y i := adjusted c (B i) (F i) (W i)
  have hp' : ∀ i ≤ n, 0 < B i := fun i hi => zero_lt_one.trans_le (hp i hi)
  have hle : B n ≤ B 0 := by
    have hh : ∀ k ≤ n, B k ≤ B 0 := by
      intro k
      induction k with
      | zero => exact fun _ => le_rfl
      | succ k ih =>
        intro hk
        exact (sub_nonneg.mp (ha.le.trans (h k hk))).trans (ih (Nat.le_of_succ_le hk))
    exact hh n le_rfl
  have he' : |Y 0 - Y n - n*d| ≤
      (1 + |c|) * D * (1 / (B n ^ σ) / (σ * a)) +
      (J + |c| * L) * (1 / B n / a) + (|c| * M + P) * (1 / B n) := by
    rw [← sum_range_sub' Y, show (n:ℝ)*d = ∑ _ ∈ range n, d by simp, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun i hi => estimate_step hd
      (hp' (i+1) (mem_range.mp hi)) (hp i (Nat.le_of_lt (mem_range.mp hi)))
      (sub_nonneg.mp (ha.le.trans (h i (mem_range.mp hi)))) (hu i (mem_range.mp hi))
      (he i (mem_range.mp hi)) (hs i (mem_range.mp hi)) (hA i (mem_range.mp hi))
      (hz (i+1) (mem_range.mp hi))).trans ?_
    simp only [sum_add_distrib, ← mul_sum, sum_range_sub (fun k => 1 / B k)]
    rw [← mul_assoc (1 + |χ / d|) D]
    have hpos := hp' 0 (Nat.zero_le n)
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (power_sum ha hσ hp' h) (by positivity))
      (mul_le_mul_of_nonneg_left (square_sum ha hp' h) (by positivity)))
      (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))
  let Z i := (W i + c * F i) / B i
  have hz' : ∀ i ≤ n, B n ≤ B i → |Z i| ≤ P * (1 / B n) := by
    intro i hi hni
    unfold Z
    rw [abs_div, abs_of_pos (hp' i hi), ← mul_div_assoc, mul_one]
    exact (div_le_div_of_nonneg_right (hz i hi) (hp' i hi).le).trans (div_le_div_of_nonneg_left hP (hp' n le_rfl) hni)
  have hid : clock c (B 0) (F 0) - clock c (B n) (F n) - n*d =
      (Y 0 - Y n - n*d) - Z 0 + Z n := by
    unfold Y adjusted Z
    ring
  rw [hid]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add he' (hz' 0 (Nat.zero_le n) hle))) (hz' n le_rfl le_rfl)).trans_eq ?_)
  unfold clockError c
  ring

/-- Uniform estimate from the adjacent expansions. The coefficient `v`
of the unadjusted step and the variation `z` of the finite part enter
together in a single readout. The trajectory can start at any point in
the tube of reference orbits. -/
theorem corrected_scale {X : Type*} [PseudoMetricSpace X]
    {T : X → X} {R : X → X → Prop} {s : ℕ → X} {Φ t v z : X → ℝ}
    {q r C K E : ℝ} (hd : 0 < d) (ha : 0 < a) (hσ : 0 < σ)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hM : 0 ≤ M) (hP : 0 ≤ P) (hC : 0 ≤ C)
    (hr : 0 ≤ r) (hK : 0 ≤ K)
    (hl : Local T (fun x => v x + z x - χ) R q L)
    (href : ∀ i ≤ n, ∃ y, R (s i) y ∧ dist (s i) y ≤ r ∧
      ∀ k : ℕ, |v (T^[k] y) + z (T^[k] y) - χ| ≤ C * q ^ k)
    (hnear : ∀ i < n, R (T (s i)) (s (i+1)) ∧ dist (T (s i)) (s (i+1)) ≤ K / B i)
    (hp : ∀ i ≤ n, 1 ≤ B i)
    (h : ∀ i < n, a ≤ B i - B (i+1)) (hu : ∀ i < n, B i - B (i+1) ≤ M)
    (hΦ : ∀ i ≤ n, |Φ (s i)| ≤ P)
    (ht : ∀ i < n, t (s i) = -d + Φ (s i) - Φ (T (s i)))
    (hb : ∀ i < n, |B (i+1) - B i - t (s i) - v (s i) / B i| ≤
      D * (1 / (B i * B i ^ σ)))
    (hz : ∀ i < n, |Φ (s (i+1)) - Φ (T (s i)) - z (s i) / B i| ≤
      E * (1 / (B i * B i ^ σ))) :
    |clock (χ/d) (B 0) (Φ (s 0)) - clock (χ/d) (B n) (Φ (s n)) - n*d| ≤
      clockError a M (χ/d) σ (D+E) (L*K/(1-q)) (L*r+C+|χ|)
        ((L*r+C)/(1-q) + |χ/d| * P) (B n) := by
  let G := fun x => v x + z x - χ
  have hL := hl.nonneg
  have hq := hl.rate
  have hdq := sub_pos.mpr hl.lt
  have hx : ∀ i ≤ n, ∀ k : ℕ, ‖G (T^[k] (s i))‖ ≤ (L*r+C) * q ^ k := by
    intro i hi k
    obtain ⟨y,hR,hy,hg⟩ := href i hi
    have hu' : ∀ j, ‖G (T^[j] y)‖ ≤ C * q ^ j := by simpa [G] using hg
    exact (hl.from_reference hR hu' k).trans (by gcongr)
  refine segment (W := fun i => correction T G (s i)) (A := fun i => v (s i) + z (s i))
    (F := fun i => Φ (s i)) hd ha hσ (by positivity) (by positivity) (by positivity)
    (by positivity) hM hp h hu ?_ ?_ ?_ ?_
  · intro i hi
    have he := (abs_add_le _ _).trans (add_le_add (hb i hi) (hz i hi))
    rw [ht i hi, ← add_mul] at he
    rw [← abs_neg]
    refine le_of_eq_of_le (congrArg (fun x : ℝ => |x|) ?_) he
    ring
  · intro i hi
    obtain ⟨hR,ht'⟩ := hnear i hi
    have he := hl.defect hR (hx i hi.le)
    rw [Real.norm_eq_abs] at he
    refine he.trans ?_
    have hb' := zero_lt_one.trans_le (hp i hi.le)
    calc
      _ ≤ L * (K / B i) / (1 - q) := by gcongr
      _ = _ := by ring
  · intro i hi
    have he := hx i hi.le 0
    simp only [G, Function.iterate_zero_apply, Real.norm_eq_abs, pow_zero, mul_one] at he
    simpa only [sub_zero] using (abs_sub_le (v (s i) + z (s i)) χ 0).trans
      (add_le_add he (le_refl |χ - 0|))
  · intro i hi
    have he := (series hq hl.lt (hx i hi)).2
    rw [Real.norm_eq_abs] at he
    refine (abs_add_le _ _).trans (add_le_add he ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hΦ i hi) (abs_nonneg _)

end Mettapedia.QuantumTheory.YangMills.CouplingDrift
