import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Resolving a shared Bernoulli decision into separate reads

Each consumer receives its own noisy copy of the decision. Inverting the
binary channel separately in each consumer recovers the original output
law after summing the copies. An absolute bound on the inverse minus the
identity gives positivity of the new densities from a bound on the ratio
of the largest to the smallest old density.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory
open scoped Classical

namespace Mettapedia.ProbabilityTheory.SharedBernoulli

def flip (t : ℝ) (a b : Bool) : ℝ := if a = b then 1 - t else t

def undo (t : ℝ) (a b : Bool) : ℝ :=
  (if a = b then 1 - t else -t) / (1 - 2*t)

variable {t : ℝ}

@[simp] theorem flip_sum (t : ℝ) (a : Bool) : ∑ b, flip t a b = 1 := by
  cases a <;> simp [flip]

theorem flip_min (ht : t ≤ 1/2) (a b : Bool) : t ≤ flip t a b := by
  unfold flip
  split <;> linarith

theorem undo_sum (ht : t < 1/2) (a : Bool) : ∑ b, undo t a b = 1 := by
  have hd : 0 < 1 - 2*t := by linarith
  cases a <;> simp [undo] <;> rw [← add_div, div_eq_iff hd.ne'] <;> ring

theorem invert (ht : t < 1/2) (a c : Bool) :
    ∑ b, flip t a b * undo t b c = if a = c then 1 else 0 := by
  have hd : 0 < 1 - 2*t := by linarith
  cases a <;> cases c <;> simp [flip, undo] <;>
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hd.ne'] <;> ring

private lemma undo_abs (h0 : 0 ≤ t) (ht : t < 1/2) (a : Bool) :
    ∑ b, |undo t a b| = 1 / (1 - 2*t) := by
  have hd : 0 < 1 - 2*t := by linarith
  have he : 0 ≤ 1 - t := by linarith
  cases a <;> simp [undo, abs_div, abs_of_nonneg h0,
    abs_of_nonneg he, abs_of_pos hd] <;> ring

variable {I : Type*} [Fintype I]

def independent (k : Bool → Bool → ℝ) (x y : I → Bool) : ℝ :=
  ∏ i, k (x i) (y i)

theorem independent_sum (k : Bool → Bool → ℝ) (x : I → Bool) :
    ∑ y, independent k x y = ∏ i, ∑ b, k (x i) b :=
  (Fintype.prod_sum (fun i (b : Bool) => k (x i) b)).symm

theorem invert_independent (ht : t < 1/2) (x z : I → Bool) :
    ∑ y, independent (flip t) x y * independent (undo t) y z =
      if x = z then 1 else 0 := by
  simp only [independent, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => flip t (x i) b * undo t b (z i))]
  simp_rw [invert ht]
  split
  · subst z
    simp
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem undo_distance (h0 : 0 ≤ t) (ht : t < 1/2) (x : I → Bool) :
    (∑ y, |independent (undo t) x y - (if x = y then 1 else 0)|) =
      1 / (1 - 2*t) ^ Fintype.card I - 1 := by
  have hd : 0 < 1 - 2*t := by linarith
  have hx : 1 ≤ independent (undo t) x x := by
    refine one_le_prod₀ ?_
    intro i _
    simp only [undo, ite_true]
    rw [le_div_iff₀ hd]
    linarith
  have he (y : I → Bool) :
      |independent (undo t) x y - (if x = y then 1 else 0)| =
        |independent (undo t) x y| - (if x = y then 1 else 0) := by
    split
    · subst y
      rw [abs_of_nonneg (sub_nonneg.mpr hx), abs_of_nonneg (by linarith)]
    · simp
  simp_rw [he]
  rw [sum_sub_distrib]
  simp only [independent, abs_prod]
  rw [← Fintype.prod_sum (fun i b => |undo t (x i) b|)]
  simp_rw [undo_abs h0 ht]
  simp

/-- The order of the coefficient bound is the number of reads in this
consumer, independent of the total population of bits. -/
theorem undo_small (h0 : 0 ≤ t) (ht : t < 1/2)
    (hk : Fintype.card I * t ≤ 1/4) (x : I → Bool) :
    (∑ y, |independent (undo t) x y - (if x = y then 1 else 0)|) ≤
      4 * (Fintype.card I : ℝ) * t := by
  rw [undo_distance h0 ht, sub_le_iff_le_add, div_le_iff₀ (pow_pos (by linarith) _)]
  have he := one_add_mul_le_pow (show -2 ≤ -(2*t) by linarith) (Fintype.card I)
  rw [← sub_eq_add_neg] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  have hz : 0 ≤ (Fintype.card I : ℝ) * t := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hk hz]

def correct (t : ℝ) (g : (I → Bool) → ℝ) (y : I → Bool) : ℝ :=
  ∑ z, independent (undo t) y z * g z

theorem recover (ht : t < 1/2) (g : (I → Bool) → ℝ) (x : I → Bool) :
    ∑ y, independent (flip t) x y * correct t g y = g x := by
  simp only [correct, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, invert_independent ht]
  simp

theorem integral_correct {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (ht : t < 1/2) (g : (I → Bool) → Ω → ℝ)
    (hi : ∀ z, Integrable (g z) μ) (hn : ∀ z, ∫ v, g z v ∂μ = 1) (y : I → Bool) :
    ∫ v, correct t (fun z => g z v) y ∂μ = 1 := by
  unfold correct
  rw [integral_finsetSum _ (fun z _ => (hi z).const_mul _)]
  simp_rw [integral_const_mul, hn, mul_one, independent_sum, undo_sum ht]
  simp

theorem variation (h0 : 0 ≤ t) (ht : t < 1/2)
    (hk : Fintype.card I * t ≤ 1/4) {g : (I → Bool) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ z, |g z| ≤ M) (y : I → Bool) :
    |correct t g y - g y| ≤ 4 * (Fintype.card I : ℝ) * t * M := by
  let f := fun z => independent (undo t) y z - (if y = z then 1 else 0)
  have he : correct t g y - g y = ∑ z, f z * g z := by
    simp [f, sub_mul, sum_sub_distrib, correct]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (undo_small h0 ht hk y) hM)
  rw [sum_mul]
  exact sum_le_sum fun z _ => (abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (hg z) (abs_nonneg _))

def noise (s D : ℝ) : ℝ := Real.exp (-4*s) / (128*D)

theorem noise_bound {s D : ℝ} (hs : 0 ≤ s) (hD : 1 ≤ D) :
    0 < noise s D ∧ noise s D < 1/2 ∧ D * noise s D ≤ 1/128 := by
  have hp : 0 < D := by linarith
  have h : D * noise s D ≤ 1 / 128 := by
    rw [noise, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith :
      -4*s ≤ 0)) hp.le]
  have h0 : 0 < noise s D := by unfold noise; positivity
  exact ⟨h0, by nlinarith, h⟩

/-- A common flip probability works for every consumer of arity at most D.
The old row bounds allow the full range of concentrations up to s. -/
theorem density_bound {s D : ℝ} (hs : 0 ≤ s) (hD : 1 ≤ D)
    (hk : (Fintype.card I : ℝ) ≤ D) {g : (I → Bool) → ℝ}
    (hg : ∀ z, Real.exp (-2*s) ≤ g z ∧ g z ≤ Real.exp (2*s)) (y : I → Bool) :
    0 < correct (noise s D) g y ∧
      |correct (noise s D) g y - g y| ≤ g y / 16 := by
  obtain ⟨h0, ht, he⟩ := noise_bound hs hD
  have hb : ∀ z, |g z| ≤ Real.exp (2*s) := fun z => by
    rw [abs_of_pos ((Real.exp_pos _).trans_le (hg z).1)]
    exact (hg z).2
  have hl := (mul_le_mul_of_nonneg_right hk h0.le).trans he
  have h := variation h0.le ht (by linarith) (Real.exp_pos _).le hb y
  have hp : 0 < D := by linarith
  have hx : 4 * D * noise s D * Real.exp (2*s) = Real.exp (-2*s) / 32 := by
    rw [show -2*s = -4*s + 2*s by ring, Real.exp_add, noise]
    field_simp
    ring
  have hu : |correct (noise s D) g y - g y| ≤ g y / 16 := by
    refine h.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num)) h0.le)
        (Real.exp_pos _).le).trans ?_)
    rw [hx]
    linarith [(hg y).1, Real.exp_pos (-2*s)]
  exact ⟨by linarith [(abs_le.mp hu).1, (hg y).1, Real.exp_pos (-2*s)], hu⟩

def coin (p : ℝ) (a : Bool) : ℝ := if a then p else 1 - p

@[simp] theorem coin_sum (p : ℝ) : ∑ a, coin p a = 1 := by simp [coin]

/-- Joint probability of all the copies of one decision. -/
def copies (t p : ℝ) (y : I → Bool) : ℝ :=
  ∑ a, coin p a * ∏ i, flip t a (y i)

theorem copies_sum (t p : ℝ) : ∑ y : I → Bool, copies t p y = 1 := by
  unfold copies
  rw [sum_comm]
  have he (a : Bool) : ∑ y : I → Bool, ∏ i, flip t a (y i) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : I) b => flip t a b)]
    simp_rw [flip_sum]
    simp
  simp_rw [← mul_sum, he, mul_one, coin_sum]

theorem copies_min (h0 : 0 ≤ t) (ht : t ≤ 1/2)
    {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (y : I → Bool) :
    t ^ Fintype.card I ≤ copies t p y := by
  calc
    _ = ∑ a, coin p a * ∏ _i : I, t := by rw [← sum_mul, coin_sum]; simp
    _ ≤ _ := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (prod_le_prod₀ (fun _ _ => h0) (fun _ _ => flip_min ht _ _))
        (by cases a <;> simp [coin, hp, hu])

theorem copies_change (h0 : 0 ≤ t) (ht : t ≤ 1/2) (p q : ℝ) (y : I → Bool) :
    |copies t q y - copies t p y| ≤ |q-p| := by
  have he (a : Bool) : ∏ i, flip t a (y i) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨prod_nonneg fun _ _ => h0.trans (flip_min ht _ _),
      prod_le_one₀ (fun _ _ => h0.trans (flip_min ht _ _)) fun i _ => by
        unfold flip
        split <;> linarith⟩
  rw [show copies t q y - copies t p y = (q-p) *
        ((∏ i, flip t true (y i)) - ∏ i, flip t false (y i)) by
          simp [copies, coin]; ring, abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith [(he true).1, (he false).1, (he true).2, (he false).2]

/-- After observing a row one may still sample its copies independently
of every other row, conditional on the original decisions. -/
def posterior (t : ℝ) (g : (I → Bool) → ℝ) (x y : I → Bool) : ℝ :=
  independent (flip t) x y * correct t g y / g x

theorem posterior_sum (ht : t < 1/2) (g : (I → Bool) → ℝ)
    (x : I → Bool) (hx : g x ≠ 0) : ∑ y, posterior t g x y = 1 := by
  unfold posterior
  rw [← sum_div, recover ht, div_self hx]

theorem posterior_pos (h0 : 0 < t) (ht : t ≤ 1/2)
    {g : (I → Bool) → ℝ} {x y : I → Bool} (hx : 0 < g x) (hy : 0 < correct t g y) :
    0 < posterior t g x y :=
  div_pos (mul_pos (prod_pos fun _ _ => h0.trans_le (flip_min ht _ _)) hy) hx

section Incidence

variable {E X : Type*} [Fintype E] [Fintype X] {J : E → Type*}
  [∀ e, Fintype (J e)] (site : Sigma J → X)

def view (a : X → Bool) (e : E) (i : J e) : Bool := a (site ⟨e,i⟩)

def reads (y : ∀ e, J e → Bool) (x : X) (j : {j // site j = x}) : Bool :=
  y j.val.1 j.val.2

private lemma regroup (t : ℝ) (p : X → ℝ) (y : ∀ e, J e → Bool) :
    ∏ x, copies t (p x) (reads site y x) =
      ∑ a : X → Bool, (∏ x, coin (p x) (a x)) *
        ∏ e, independent (flip t) (view site a e) (y e) := by
  unfold copies
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [prod_mul_distrib]
  congr 1
  let f := fun j : Sigma J => flip t (a (site j)) (y j.1 j.2)
  change _ = ∏ e, ∏ i : J e, f ⟨e,i⟩
  rw [← Fintype.prod_sigma f, ← Fintype.prod_fiberwise site f]
  refine prod_congr rfl fun x _ => prod_congr rfl fun j _ => ?_
  simp only [f, j.property, reads]

/-- Every read can be assigned to any site, with no restriction on
repeated reads, overlaps or the number of connected components. -/
theorem sum_copies (ht : t < 1/2) (p : X → ℝ) (g : ∀ e, (J e → Bool) → ℝ) :
    ∑ y : ∀ e, J e → Bool, (∏ x, copies t (p x) (reads site y x)) *
        (∏ e, correct t (g e) (y e)) =
      ∑ a : X → Bool, (∏ x, coin (p x) (a x)) * ∏ e, g e (view site a e) := by
  simp_rw [regroup, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_assoc, ← prod_mul_distrib]
  rw [← mul_sum, ← Fintype.prod_sum (fun e y =>
    independent (flip t) (view site a e) y * correct t (g e) y)]
  simp_rw [recover ht]

theorem total (ht : t < 1/2) (p : X → ℝ) :
    ∑ y : ∀ e, J e → Bool, ∏ x, copies t (p x) (reads site y x) = 1 := by
  have he (e : E) (y : J e → Bool) : correct t (fun _ => 1) y = 1 := by
    simp only [correct, mul_one, independent_sum]
    simp_rw [undo_sum ht]
    simp
  have h := sum_copies site ht p (fun _ _ => 1)
  simp_rw [he] at h
  simp only [prod_const_one, mul_one] at h
  rw [h, ← Fintype.prod_sum (fun x => coin (p x))]
  simp_rw [coin_sum]
  simp

/-- Keeping the original bits and drawing their copies after observing
the rows gives exactly the same joint density of copies and outputs. -/
theorem sum_posterior (t : ℝ) (p : X → ℝ) (g : ∀ e, (J e → Bool) → ℝ)
    (hg : ∀ e z, g e z ≠ 0) (y : ∀ e, J e → Bool) :
    ∑ a : X → Bool, (∏ x, coin (p x) (a x)) *
        ∏ e, g e (view site a e) * posterior t (g e) (view site a e) (y e) =
      (∏ x, copies t (p x) (reads site y x)) * ∏ e, correct t (g e) (y e) := by
  rw [regroup, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_assoc, ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun e _ => mul_div_cancel₀ _ (hg e _)

end Incidence

end Mettapedia.ProbabilityTheory.SharedBernoulli
