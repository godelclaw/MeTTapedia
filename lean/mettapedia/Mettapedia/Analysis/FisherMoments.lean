import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Fourth-order test on inverse squared zeros

A sign test on three real power sums forces points away from both axes.
Locations are indexed with repetition. The bounds on the power sums and
on the small moduli enter explicitly, so no hypothesis on simple zeros
or on the enumeration of any particular partition function is needed.
-/

noncomputable section

namespace Mettapedia.Analysis.FisherMoments

def score (x : ℂ) : ℝ := (x ^ 4).re - 3/5 * (x ^ 3).re + 1/8 * (x ^ 2).re

private theorem quadratic (u v : ℝ) (hw : v ≤ 1/10) :
    0 ≤ (1-6*v+v^2)*u^2 - 3/5*(1-3*v)*u + 1/8*(1-v) := by
  have ha : 0 < 1-6*v+v^2 := by nlinarith
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*(1-6*v+v^2) by positivity)
  have he : 0 ≤ 7/50 - 67/50*v + 13/50*v^2 - 1/2*v^3 := by
    nlinarith [mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hw)]
  nlinarith only [he, sq_nonneg (2*(1-6*v+v^2)*u - 3/5*(1-3*v))]

theorem score_nonneg {x : ℂ} (h : 10*x.im^2 ≤ x.re^2) : 0 ≤ score x := by
  by_cases hx : x.re = 0
  · have hi : x.im = 0 := by nlinarith
    have hz : x = 0 := Complex.ext hx hi
    simp [hz, score]
  have hp := sq_pos_of_ne_zero hx
  let v := x.im^2/x.re^2
  have hs : v*x.re^2 = x.im^2 := div_mul_cancel₀ _ hp.ne'
  have hv : v ≤ 1/10 := (div_le_iff₀ hp).mpr (by linarith)
  have he : score x = x.re^2*((1-6*v+v^2)*x.re^2 -
      3/5*(1-3*v)*x.re + 1/8*(1-v)) := by
    have hh : score x = (x.re^4 - 6*x.re^2*x.im^2 + (x.im^2)^2) -
        3/5*(x.re^3 - 3*x.re*x.im^2) + 1/8*(x.re^2-x.im^2) := by
      simp only [score, pow_succ, pow_zero, Complex.mul_re, Complex.mul_im,
        Complex.one_re, Complex.one_im]
      ring
    rw [hh, ← hs]
    ring
  exact he.symm ▸ mul_nonneg hp.le (quadratic _ v hv)

theorem sector {z : ℂ} (h : z.im ^ 2 ≥ 42*z.re ^ 2 ∨ z.re ^ 2 ≥ 42*z.im ^ 2) :
    0 ≤ score (-(z^2)⁻¹) := by
  apply score_nonneg
  simp only [Complex.neg_im, Complex.neg_re, neg_sq, Complex.inv_im, Complex.inv_re, div_pow]
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simp only [pow_two, Complex.mul_re, Complex.mul_im]
  rcases h with h | h
  · nlinarith only [mul_nonneg (sq_nonneg z.im) (sub_nonneg.mpr h), sq_nonneg (z.re^2)]
  · nlinarith only [mul_nonneg (sq_nonneg z.re) (sub_nonneg.mpr h), sq_nonneg (z.im^2)]

theorem cost (x : ℂ) :
    -score x ≤ ‖x‖^2 * (‖x‖^2 + 3/5*‖x‖ + 1/8) := by
  have h (k : ℕ) := Complex.abs_re_le_norm (x^k)
  simp only [norm_pow, abs_le] at h
  unfold score
  linarith only [(h 2).1, (h 3).2, (h 4).1]

theorem cost_small {x : ℂ} (h : ‖x‖ ≤ 1/100) : -score x ≤ ‖x‖^2/7 := by
  refine (cost x).trans ?_
  rw [show ‖x‖^2 / 7 = ‖x‖^2 * (1/7) by ring]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  nlinarith only [norm_nonneg x, h, pow_le_pow_left₀ (norm_nonneg x) h 2]

/-- An indefinite three-moment test. Outside the exceptional set one may
either certify the sector, or charge a tail to a summable envelope. -/
theorem count {ι : Type*} {x : ι → ℂ} {e : ι → ℝ} {a b c t U : ℝ} (s : Finset ι)
    (h2 : HasSum (fun i => (x i ^ 2).re) a)
    (h3 : HasSum (fun i => (x i ^ 3).re) b)
    (h4 : HasSum (fun i => (x i ^ 4).re) c)
    (he : HasSum e t) (hn : ∀ i, 0 ≤ e i)
    (hu : 1 ≤ U) (hx : ∀ i ∈ s, ‖x i‖ ≤ U)
    (ht : ∀ i ∉ s, 0 ≤ score (x i) ∨ (‖x i‖ ≤ 1/100 ∧ ‖x i‖^2/7 ≤ e i)) :
    3/5*b - c - 1/8*a - t ≤ s.card * (2*U^4) := by
  classical
  have hs : HasSum (fun i => if i ∈ s then 2*U^4 else 0) (s.card * (2*U^4)) := by
    have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ι) (s := s)
      (f := fun i => if i ∈ s then 2*U^4 else 0) (fun i hi => by simp [hi])
    simpa using h
  have hcost (i) : -score (x i) ≤ (if i ∈ s then 2*U^4 else 0) + e i := by
    split_ifs with hi
    · refine (cost _).trans ((le_add_of_le_of_nonneg ?_ (hn i)))
      have hp := hx i hi
      have hq : ‖x i‖^2 ≤ U^2 := by gcongr
      calc
        _ ≤ U^2 * (2*U^2) := mul_le_mul hq (by nlinarith)
          (by positivity) (sq_nonneg _)
        _ = _ := by ring
    · rcases ht i hi with h | ⟨hl,hr⟩
      · exact neg_nonpos.mpr h |>.trans (by simpa using hn i)
      · simpa only [zero_add] using (cost_small hl).trans hr
  have hh := ((h4.sub (h3.mul_left (3/5))).add (h2.mul_left (1/8))).neg
  linarith only [hasSum_le hcost hh (hs.add he)]

variable {ι : Type*} {z : ι → ℂ} {V : ℝ}

/-- The fourth-power tail needed by the test. The disk count is stated
for all finite subfamilies and may include repeated locations. -/
theorem tail (hV : 0 ≤ V)
    (hd : ∀ r : ℝ, 32 ≤ r → ∀ u : Finset ι, (∀ i ∈ u, ‖z i‖ < r) →
      (u.card : ℝ) ≤ 24*V*r) :
    ∃ t ≤ V/4096, HasSum (fun i => if 32 ≤ ‖z i‖ then 1/(7*‖z i‖^4) else 0) t := by
  classical
  let f (i : ι) := if 32 ≤ ‖z i‖ then 1/(7*‖z i‖^4) else 0
  have hn : 0 ≤ f := by
    intro i
    change 0 ≤ f i
    unfold f
    split <;> positivity
  have h (k : ℕ) (u : Finset ι) (hu : ∀ i ∈ u, ‖z i‖ < 32*2^k) :
      ∑ i ∈ u, f i ≤ V/4096 - V/(4096*(2^k)^3) := by
    induction k generalizing u with
    | zero =>
      have hh : ∑ i ∈ u, f i = 0 := Finset.sum_eq_zero fun i hi => by
        have hlt : ‖z i‖ < 32 := by simpa using hu i hi
        simp [f, hlt.not_ge]
      rw [hh]
      norm_num
    | succ k ih =>
      let r := (2:ℝ)^k
      have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
      have hr' : 0 < r := by linarith
      let p (i : ι) := ‖z i‖ < 32*r
      rw [← Finset.sum_filter_add_sum_filter_not u p]
      have h₁ := ih (u.filter p) (fun _ hi => (Finset.mem_filter.mp hi).2)
      have h₂ : (∑ i ∈ u with ¬p i, f i) ≤ (24*V*(32*(r*2))) * (1/(7*(32*r)^4)) := by
        apply le_trans (Finset.sum_le_card_nsmul _ _ (1/(7*(32*r)^4)) ?_)
        · rw [nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply hd _ (by linarith)
          intro i hi
          simpa only [pow_succ, r] using hu i (Finset.mem_filter.mp hi).1
        · intro i hi
          have hh : 32*r ≤ ‖z i‖ := le_of_not_gt (Finset.mem_filter.mp hi).2
          have hl : 32 ≤ ‖z i‖ := by linarith
          simp only [f, hl]
          exact one_div_le_one_div_of_le (by positivity) (by gcongr)
      refine (add_le_add h₁ h₂).trans ?_
      rw [pow_succ]
      change V/4096 - V/(4096*r^3) + _ ≤ V/4096 - V/(4096*(r*2)^3)
      field_simp
      linarith
  have he (u : Finset ι) : ∑ i ∈ u, f i ≤ V/4096 := by
    obtain ⟨m, hm⟩ := (u.image fun i => ‖z i‖).exists_le
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt m (show (1:ℝ) < 2 by norm_num)
    apply le_trans (h k u ?_) (sub_le_self _ (by positivity))
    intro i hi
    have hh := hm _ (Finset.mem_image_of_mem _ hi)
    linarith [show (0:ℝ) < 2^k by positivity]
  exact ⟨_, Real.tsum_le_of_sum_le hn he, (summable_of_sum_le hn he).hasSum⟩

/-- Inverse squared variable for the zeros paired by reflection through zero. -/
def point (z : ℂ) := -(z^2)⁻¹

/-- Under the three moment identities of the four-dimensional Wilson cube,
a common empty disk and a linear disk count force an extensive count
of zeros in a bounded region separated from both axes. The hypotheses
on the partition function must be verified separately. -/
theorem off_axis {U : ℝ} (hV : 0 ≤ V) (hu : 1 ≤ U)
    (hd : ∀ r : ℝ, 32 ≤ r → ∀ u : Finset ι, (∀ i ∈ u, ‖z i‖ < r) →
      (u.card : ℝ) ≤ 24*V*r)
    (hx : ∀ i, ‖point (z i)‖ ≤ U)
    (h2 : HasSum (fun i => (point (z i) ^ 2).re) (V/32))
    (h3 : HasSum (fun i => (point (z i) ^ 3).re) (7*V/512))
    (h4 : HasSum (fun i => (point (z i) ^ 4).re) (31*V/7680))
    (s : Finset ι)
    (hs : ∀ i, i ∈ s ↔ ‖z i‖ < 32 ∧ (z i).im^2 < 42*(z i).re^2 ∧
                               (z i).re^2 < 42*(z i).im^2) :
    V/61440 ≤ s.card * (2*U^4) := by
  obtain ⟨t, ht, he⟩ := tail hV hd
  have hn (i) : 0 ≤ if 32 ≤ ‖z i‖ then 1/(7*‖z i‖^4) else 0 := by split <;> positivity
  apply le_trans _ (count s h2 h3 h4 he hn hu (fun i _ => hx i) ?_)
  · linarith
  intro i hi
  rw [hs] at hi
  by_cases hb : 32 ≤ ‖z i‖
  · right
    simp only [point, norm_neg, norm_inv, norm_pow, hb, ↓reduceIte]
    constructor
    · rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    · apply le_of_eq
      rw [inv_pow]
      ring
  · left
    apply sector
    push Not at hi hb
    exact or_iff_not_imp_left.mpr fun h => hi hb (lt_of_not_ge h)

end Mettapedia.Analysis.FisherMoments
