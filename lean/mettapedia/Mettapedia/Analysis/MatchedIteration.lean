import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Comparing two nonlinear iterations by matching one terminal coordinate

A step approximately preserves a scalar and sends the other coordinates
into a small ball. Complex interpolation of the increment and the new
coordinates turns these bounds into estimates on differences. We can
adjust one real parameter of the second trajectory to make the terminal
scalars equal. A backwards estimate then bounds earlier scalar differences
by the other differences, which decrease geometrically going forward.
The spaces and normalizations of the latter may change at each step.
-/

noncomputable section
set_option autoImplicit false

open Metric Set Finset

namespace Mettapedia.Analysis.MatchedIteration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r D M q : ℝ} {a b : E}

/-- Bounds on the endpoints and, for nearby inputs at distance D, a
complex interpolation on the disk of input radius r. -/
def Disk (r D M : ℝ) (a b : E) : Prop :=
  ‖a‖ ≤ M ∧ ‖b‖ ≤ M ∧ (D < r → ∃ f : ℂ → E,
    DifferentiableOn ℂ f (ball 0 r) ∧ (∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ M) ∧
    f 0 = a ∧ f D = b)

theorem Disk.bound (h : Disk r D M a b) (hr : 0 < r) (hd : 0 ≤ D)
    (hq : 2 * M ≤ q * r) : ‖b-a‖ ≤ q * D := by
  obtain ⟨ha,hb,hf⟩ := h
  rcases lt_or_ge D r with hD|hD
  · obtain ⟨f,hn,hm,h₀,h₁⟩ := hf hD
    have hu : MapsTo f (ball 0 r) (closedBall (f 0) (2*M)) := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm_sub, h₀]
      linarith only [norm_sub_le (f z) a, hm z hz, ha]
    have hz : (D : ℂ) ∈ ball (0 : ℂ) r := by
      simpa [Real.norm_eq_abs,abs_of_nonneg hd] using hD
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hn hu hz
    rw [h₀,h₁,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd,
      dist_eq_norm_sub] at h
    exact h.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).mpr hq) hd)
  · have hq' := nonneg_of_mul_nonneg_left
      ((mul_nonneg (by norm_num) ((norm_nonneg _).trans ha)).trans hq) hr
    linarith only [norm_sub_le b a,ha,hb,hq,mul_le_mul_of_nonneg_left hD hq']

variable {e s : ℕ → ℝ} {n : ℕ}

private theorem backward (h : e n ≤ s n) (hq : q + q < 1) (hs : ∀ i, 0 ≤ s i)
    (step : ∀ i < n, s (i+1) ≤ q * max (e i) (s i) ∧
      e i ≤ e (i+1) + q * max (e i) (s i))
    (i : ℕ) (hi : i ≤ n) : e i ≤ s i := by
  induction hi using Nat.decreasingInduction with
  | self => exact h
  | of_succ i hi ih =>
    obtain ⟨ha,hb⟩ := step i hi
    rcases le_or_gt (e i) (s i) with hle|hle
    · exact hle
    · have hu := mul_lt_mul_of_pos_right hq ((hs i).trans_lt hle)
      rw [max_eq_left hle.le] at ha hb
      linarith

/-- A terminal constraint suffices. The input scalar difference can be
larger than the final one and need not be prescribed independently. -/
theorem geometric (h : e n ≤ s n) (hp : 0 ≤ q) (hq : q + q < 1)
    (hs : ∀ i, 0 ≤ s i)
    (step : ∀ i < n, s (i+1) ≤ q * max (e i) (s i) ∧
      e i ≤ e (i+1) + q * max (e i) (s i))
    (i : ℕ) (hi : i ≤ n) :
    e i ≤ s i ∧ s i ≤ q^i * s 0 := by
  have hb := backward h hq hs step
  refine ⟨hb i hi, ?_⟩
  induction i with
  | zero => simp
  | succ i ih =>
    have hh := (step i hi).1
    rw [max_eq_right (hb i (Nat.le_of_succ_le hi))] at hh
    rw [pow_succ', mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hi)) hp)

/-- The parameter adjustment is independent of every coordinate
other than the two terminal scalars. -/
theorem match_terminal {z c u : ℝ} {F : ℝ → ℝ}
    (h : ContinuousOn F (Icc (z-1) (z+1)))
    (hu : |u-(z+c)| ≤ 1/4) (hf : ∀ w ∈ Icc (z-1) (z+1), |F w-(w+c)| ≤ 1/4) :
    ∃ w ∈ Icc (z-1) (z+1), F w = u := by
  have hz : z-1 ≤ z+1 := by linarith
  apply intermediate_value_Icc hz h
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  have hL := (abs_le.mp (hf _ (left_mem_Icc.mpr hz))).2
  have hR := (abs_le.mp (hf _ (right_mem_Icc.mpr hz))).1
  constructor <;> linarith

variable {X : ℕ → Type*} [∀ i, NormedAddCommGroup (X i)]
    [∀ i, NormedSpace ℂ (X i)] {u v C : ℕ → ℝ} {x y : (i : ℕ) → X i}

/-- Only the increments of the scalar, and the values of the
other coordinates, have to be small on the complex disks. -/
def Window (r : ℝ) (C u v : ℕ → ℝ) (x y : (i : ℕ) → X i) (i : ℕ) : Prop :=
  let D := max |v i-u i| ‖y i-x i‖
  Disk r D (r/8) (x (i+1)) (y (i+1)) ∧
  Disk r D (C i*r/2) ((u (i+1)-u i : ℝ) : ℂ) ((v (i+1)-v i : ℝ) : ℂ)

theorem Window.step {i : ℕ} (h : Window r C u v x y i) (hr : 0 < r) :
    ‖y (i+1) - x (i+1)‖ ≤ 1/4 * max |v i-u i| ‖y i-x i‖ ∧
    |v i-u i| ≤ |v (i+1)-u (i+1)| + C i * max |v i-u i| ‖y i-x i‖ := by
  have hd : 0 ≤ max |v i-u i| ‖y i-x i‖ := le_max_of_le_left (abs_nonneg (v i-u i))
  refine ⟨h.1.bound hr hd (by linarith), ?_⟩
  have hb := h.2.bound (q := C i) hr hd (by linarith)
  rw [← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs] at hb
  obtain ⟨hl,hr'⟩ := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith only [hr',neg_le_abs (v (i+1)-u (i+1))],
    by linarith only [hl,le_abs_self (v (i+1)-u (i+1))]⟩

/-- After matching, the discrepancy decreases geometrically and the
initial scalar difference costs only a discounted sum of feedbacks.
Use this for any number of families of remaining coordinates with the
same pair of scalar histories. -/
theorem matched (hr : 0 < r) (ht : v n = u n)
    (hc : ∀ i < n, C i ∈ Set.Icc 0 (1/4)) (hw : ∀ i < n, Window r C u v x y i) :
    (∀ i ≤ n, |v i-u i| ≤ ‖y i-x i‖ ∧ ‖y i-x i‖ ≤ (1/4 : ℝ)^i * ‖y 0-x 0‖) ∧
    |v 0-u 0| ≤ (∑ i ∈ range n, C i * (1/4 : ℝ)^i) * ‖y 0-x 0‖ := by
  have hg := geometric (e := fun i => |v i-u i|) (s := fun i => ‖y i-x i‖)
    (n := n) (q := 1/4) (by simp [ht]) (by norm_num) (by norm_num)
    (fun _ => norm_nonneg _) (by
      intro i hi
      obtain ⟨hl,hr'⟩ := (hw i hi).step hr
      exact ⟨hl,hr'.trans (add_le_add_right
        (mul_le_mul_of_nonneg_right (hc i hi).2 (le_max_of_le_left (abs_nonneg _))) _)⟩)
  refine ⟨hg, ?_⟩
  have hb : ∀ i ∈ range n, |v i-u i| - |v (i+1)-u (i+1)| ≤
      C i * (1/4 : ℝ)^i * ‖y 0-x 0‖ := by
    intro i hi
    have hh := mem_range.mp hi
    obtain ⟨hl,hu⟩ := hg i hh.le
    have h := ((hw i hh).step hr).2
    rw [max_eq_right hl] at h
    rw [mul_assoc]
    exact (sub_le_iff_le_add'.mpr h).trans (mul_le_mul_of_nonneg_left hu (hc i hh).1)
  have he := sum_le_sum hb
  rw [sum_range_sub' (fun i => |v i-u i|),← sum_mul,ht,sub_self,abs_zero,sub_zero] at he
  exact he

end Mettapedia.Analysis.MatchedIteration
