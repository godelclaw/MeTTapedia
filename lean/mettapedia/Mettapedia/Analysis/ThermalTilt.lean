import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A momentum response from separated odd measurements

An odd real slab has skew-adjoint transfer matrix. Its autocorrelations on a
time circle at disjoint placements have a common negative contribution from
the energy diagonal. Bound this diagonal using the second moment of a sum
of substitute measurements, allowing error at every separated pair.
Only the substitutes require bounds on coincident observations.
-/

open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

namespace Mettapedia.Analysis.ThermalTilt

variable {ι α : Type*}

/-- The diagonal bound follows from positivity on the vector of all ones.
The comparison away from the diagonal needs only one inequality. -/
theorem separated (s : Finset ι) (G : ι → ι → ℝ)
    (hs : 1 < (s.card : ℝ)) (hG : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, G a b)
    {K δ J : ℝ} (hd : ∀ a ∈ s, G a a ≤ K)
    (hoff : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → G a b ≤ δ - J) :
    J ≤ K / (s.card - 1 : ℝ) + δ := by
  classical
  have hrow (a) (ha : a ∈ s) :
      ∑ b ∈ s, G a b ≤ K + (s.card - 1 : ℝ) * (δ - J) := by
    calc
      _ ≤ ∑ b ∈ s, ((if a = b then K - (δ - J) else 0) + (δ - J)) := by
        refine Finset.sum_le_sum fun b hb => ?_
        by_cases e : a = b
        · subst b
          simpa using hd a ha
        · simpa [e] using hoff a ha b hb e
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq_of_mem s a (fun _ => K - (δ - J)) ha,
          Finset.sum_const, nsmul_eq_mul]
        ring
  have h := hG.trans (Finset.sum_le_sum hrow)
  rw [Finset.sum_const, nsmul_eq_mul] at h
  have hh := nonneg_of_mul_nonneg_right h (by linarith : 0 < (s.card : ℝ))
  rw [← sub_le_iff_le_add, le_div_iff₀ (sub_pos.mpr hs)]
  linarith

/-- Summand of the real two-slab trace, with arbitrary positive gap weights. -/
def term (X : α → α → ℂ) (w : α → α → ℝ) (p : α × α) : ℝ :=
  w p.1 p.2 * (X p.1 p.2 * X p.2 p.1).re

theorem term_eq (X : α → α → ℂ) (hX : ∀ i j, X j i = -conj (X i j))
    (w : α → α → ℝ) (p : α × α) :
    term X w p = -(w p.1 p.2 * ‖X p.1 p.2‖ ^ 2) := by
  simp only [term, hX p.1 p.2, mul_neg, Complex.mul_conj, Complex.neg_re, Complex.ofReal_re,
    Complex.sq_norm]

/-- Every gap gives the same one-sided estimate, including repeated eigenvalues. -/
theorem diagonal (X : α → α → ℂ) (hX : ∀ i j, X j i = -conj (X i j))
    (w : α → α → ℝ) (hw : ∀ i j, 0 ≤ w i j) (ht : Summable (term X w))
    (s : Finset α) :
    ∑' p, term X w p ≤ -(∑ i ∈ s, w i i * ‖X i i‖ ^ 2) := by
  classical
  let diag : α → α × α := fun i => (i,i)
  have hn (p : α × α) : 0 ≤ -term X w p := by
    rw [term_eq X hX, neg_neg]
    exact mul_nonneg (hw _ _) (sq_nonneg _)
  have h := ht.neg.sum_le_tsum (s.image diag) fun p _ => hn p
  rw [tsum_neg, Finset.sum_image (Set.injOn_of_injective
    (show Function.Injective diag from fun _ _ e => congrArg Prod.fst e))] at h
  simpa only [diag, term_eq X hX, neg_neg] using neg_le_neg h

/-- The diagonal response may be tested with any real spectral multiplier.
In a thermal shift it is the axial momentum times the period.
The identity on the diagonal says that the total margin between the
two insertions is independent of their displacement. -/
theorem response (s : Finset ι) (G : ι → ι → ℝ)
    (hs : 1 < (s.card : ℝ)) (hG : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, G a b)
    {K δ : ℝ} (hd : ∀ a ∈ s, G a a ≤ K)
    (X : α → α → ℂ) (hX : ∀ i j, X j i = -conj (X i j))
    (ρ c p : α → ℝ) (hρ : ∀ i, 0 ≤ ρ i)
    (hw : ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
      ∃ w : α → α → ℝ, (∀ i j, 0 ≤ w i j) ∧ (∀ i, w i i = ρ i * c i ^ 2) ∧
        Summable (term X w) ∧ G a b ≤ δ + ∑' t, term X w t)
    (hp : Summable fun i => ρ i * p i ^ 2) :
    Summable (fun i => ρ i * p i * c i * (X i i).im) ∧
    (∑' i, ρ i * p i * c i * (X i i).im) ^ 2 ≤
      (∑' i, ρ i * p i ^ 2) * (K / (s.card - 1 : ℝ) + δ) := by
  have hdiag (t : Finset α) : (∑ i ∈ t, ρ i * c i ^ 2 * ‖X i i‖ ^ 2) ≤ K / (s.card - 1 : ℝ) + δ := by
    refine separated s G hs hG hd fun a ha b hb hab => ?_
    obtain ⟨w, hw₀, hw₁, ht, h⟩ := hw a ha b hb hab
    have hh := diagonal X hX w hw₀ ht t
    simp only [hw₁] at hh
    exact h.trans ((add_le_add_right hh _).trans_eq (sub_eq_add_neg _ _).symm)
  let f i := Real.sqrt (ρ i) * p i
  let g i := Real.sqrt (ρ i) * (c i * (X i i).im)
  have he (i) : ρ i * p i * c i * (X i i).im = f i * g i := by
    dsimp [f,g]
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hρ i)]
    ring
  have hdg (i) : g i ^ 2 ≤ ρ i * c i ^ 2 * ‖X i i‖ ^ 2 := by
    simp only [g, mul_pow, Real.sq_sqrt (hρ i), ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hρ i) (sq_nonneg _))
    rw [Complex.sq_norm, Complex.normSq_apply, sq]
    exact le_add_of_nonneg_left (mul_self_nonneg _)
  have hg (t : Finset α) : (∑ i ∈ t, g i ^ 2) ≤ K / (s.card - 1 : ℝ) + δ :=
    (Finset.sum_le_sum fun i _ => hdg i).trans (hdiag t)
  have hsg : Summable (fun i => g i ^ 2) := summable_of_sum_le (fun _ => sq_nonneg _) hg
  have hr : Summable (fun i => ρ i * p i * c i * (X i i).im) := by
    refine Summable.of_norm_bounded (hp.add hsg) fun i => ?_
    change ‖ρ i * p i * c i * (X i i).im‖ ≤ ρ i * p i ^ 2 + g i ^ 2
    rw [he, Real.norm_eq_abs, abs_le, show ρ i * p i ^ 2 = f i ^ 2 by
      simp only [f, mul_pow, Real.sq_sqrt (hρ i)]]
    constructor <;> nlinarith [sq_nonneg (f i - g i), sq_nonneg (f i + g i)]
  refine ⟨hr, le_of_tendsto (hr.hasSum.pow 2) (Filter.Eventually.of_forall fun t => ?_)⟩
  change (∑ i ∈ t, ρ i * p i * c i * (X i i).im) ^ 2 ≤ _
  simp_rw [he]
  refine (Finset.sum_mul_sq_le_sq_mul_sq t f g).trans
    (mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (tsum_nonneg fun i => mul_nonneg (hρ i) (sq_nonneg _)))
  · simpa only [f, mul_pow, Real.sq_sqrt (hρ _)] using
      hp.sum_le_tsum t (fun i _ => mul_nonneg (hρ i) (sq_nonneg _))
  · exact hg t

/-- If the heat ratio at half the period is at most exp B, momentum
in units of inverse period has second moment at most 8 B² + 32.
The inequality only needs the corresponding exponential moment. -/
theorem half_period {ρ p : α → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (h₁ : HasSum ρ 1) {B : ℝ}
    (hhalf : Summable fun i => ρ i * Real.exp (|p i| / 2))
    (hupper : (∑' i, ρ i * Real.exp (|p i| / 2)) ≤ Real.exp B) :
    Summable (fun i => ρ i * p i ^ 2) ∧ (∑' i, ρ i * p i ^ 2) ≤ 8 * B ^ 2 + 32 := by
  have he (x : ℝ) :
      x ^ 2 ≤ 8 * B ^ 2 + 32 * (Real.exp (|x| / 2) / Real.exp B) := by
    let u := (|x| / 2 - B) / 2
    have hu : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    rw [← Real.exp_sub, show |x| / 2 - B = u + u by dsimp [u]; ring, Real.exp_add]
    have ha : |x| ≤ 2 * B + 4 * Real.exp u := by dsimp [u] at *; linarith
    have h := pow_le_pow_left₀ (abs_nonneg x) ha 2
    rw [sq_abs] at h
    nlinarith [sq_nonneg (2 * B - 4 * Real.exp u)]
  have hs := (h₁.mul_left (8 * B ^ 2)).add
    (hhalf.hasSum.mul_left (32 / Real.exp B))
  have hb (i : α) : ρ i * p i ^ 2 ≤
      8 * B ^ 2 * ρ i + 32 / Real.exp B * (ρ i * Real.exp (|p i| / 2)) := by
    refine (mul_le_mul_of_nonneg_left (he (p i)) (hρ i)).trans_eq ?_
    ring
  have hnn (i : α) : 0 ≤ ρ i * p i ^ 2 := mul_nonneg (hρ i) (sq_nonneg _)
  have hsum : Summable (fun i => ρ i * p i ^ 2) :=
    Summable.of_nonneg_of_le hnn hb hs.summable
  refine ⟨hsum, (hsum.tsum_le_tsum hb hs.summable).trans ?_⟩
  rw [hs.tsum_eq, mul_one]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left hupper
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 32) (Real.exp_pos B).le)).trans_eq ?_)
  exact div_mul_cancel₀ _ (Real.exp_pos _).ne'

end Mettapedia.Analysis.ThermalTilt
