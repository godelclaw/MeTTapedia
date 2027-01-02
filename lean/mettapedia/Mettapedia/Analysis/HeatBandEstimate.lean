import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Width of a spectral band from heat measurements

Consider consecutive moments of a positive finite discrete measure on
the unit interval. The comparison data are a finite sum of exponentials
with arbitrary affine amplitudes. A squared difference at each reference
point kills this comparison, including the first derivative term.

This bounds a positive moment centered on the entire reference set. The
constant depends on the number of reference points. To localize at a
single reference point we also pay for separation from the other points.
No simplicity or separation is required of the measured spectrum.
-/

set_option autoImplicit false
noncomputable section

open Finset

namespace Mettapedia.Analysis.HeatBandEstimate

variable {ι κ : Type*}

def heat (x w : ι → ℝ) (n : ℕ) := ∑' i, w i * x i ^ n

def model (s : Finset κ) (u a b : κ → ℝ) (n : ℕ) :=
  ∑ j ∈ s, (a j + n * b j) * u j ^ n

def difference (z : ℝ) (f : ℕ → ℝ) (n : ℕ) :=
  f (n+2) - 2*z*f (n+1) + z^2*f n

variable {x w : ι → ℝ} {u : κ → ℝ} {s : Finset κ}

private theorem distance_sq (h : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    (x i - z)^2 ≤ 1 := by
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr
    ⟨by linarith [(h i).1, hz.2], by linarith [(h i).2, hz.1]⟩)

private theorem moments (h : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ i, 0 ≤ w i) (hs : Summable w) (n : ℕ) :
    Summable fun i => w i * x i ^ n :=
  Summable.of_nonneg_of_le (fun i => mul_nonneg (hw i) (pow_nonneg (h i).1 n))
    (fun i => mul_le_of_le_one_right (hw i) (pow_le_one₀ (h i).1 (h i).2)) hs

theorem difference_heat (h : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ i, 0 ≤ w i) (hs : Summable w) (z : ℝ) :
    difference z (heat x w) = heat x (fun i => w i * (x i-z)^2) := by
  funext n
  unfold difference heat
  have H := moments h hw hs
  rw [← tsum_mul_left, ← tsum_mul_left, ← (H _).tsum_sub ((H _).mul_left _),
    ← ((H _).sub ((H _).mul_left _)).tsum_add ((H _).mul_left _)]
  apply tsum_congr
  intro i
  simp only
  ring

theorem difference_model [DecidableEq κ] (s : Finset κ) (u a b : κ → ℝ)
    (i : κ) (hi : i ∉ s) :
    difference (u i) (model (insert i s) u a b) =
    model s u (fun j => a j * (u j - u i)^2 + 2 * b j * u j * (u j - u i))
      (fun j => b j * (u j - u i)^2) := by
  funext n
  simp only [difference, model, sum_insert hi, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  rw [mul_add (2 * _), mul_add (_ ^ 2), add_sub_add_comm, add_add_add_comm]
  have he : (a i + (n + 2 : ℝ)*b i)*u i^(n+2) -
      2*u i*((a i + (n+1 : ℝ)*b i)*u i^(n+1)) +
      u i^2*((a i + (n:ℝ)*b i)*u i^n) = 0 := by ring
  rw [he, zero_add, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

lemma difference_error {ε z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    {f g : ℕ → ℝ} (n : ℕ) (h : ∀ k ≤ n+2, |f k - g k| ≤ ε) :
    |difference z f n - difference z g n| ≤ 4 * ε := by
  rw [show difference z f n - difference z g n =
        (f (n+2) - g (n+2)) - 2*z*(f (n+1)-g (n+1)) + z^2*(f n-g n) by
        unfold difference; ring]
  refine (abs_add_le ..).trans ?_
  refine (add_le_add_left (abs_sub ..) _).trans ?_
  rw [abs_mul, abs_mul (z^2), abs_of_nonneg (sq_nonneg z),
    abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hz.1)]
  have h₁ := mul_le_mul (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 2) hz.2)
    (h (n+1) (by omega)) (abs_nonneg _) (by norm_num)
  have h₀ := mul_le_mul (pow_le_one₀ hz.1 hz.2 (n := 2)) (h n (by omega))
    (abs_nonneg _) zero_le_one
  linarith [h (n+2) le_rfl]

/-- With small error for 2|s| + 1 consecutive moments, control the
integral of the full product of squared distances. -/
theorem weighted (s : Finset κ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hu : ∀ j ∈ s, u j ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ i, 0 ≤ w i) (hs : Summable w) {a b : κ → ℝ} {ε : ℝ}
    (h : ∀ n ≤ 2 * #s, |heat x w n - model s u a b n| ≤ ε) :
    (∑' i, w i * ∏ j ∈ s, (x i - u j)^2) ≤ 4^#s * ε := by
  classical
  induction s using Finset.induction_on generalizing w a b ε with
  | empty =>
    simpa [model, heat] using (le_abs_self _).trans (h 0 (Nat.zero_le _))
  | @insert j s hj ih =>
    let w' := fun i => w i * (x i - u j)^2
    have hz := hu j (mem_insert_self _ _)
    have hw' : ∀ i, 0 ≤ w' i := fun i => mul_nonneg (hw i) (sq_nonneg _)
    have hs' : Summable w' := Summable.of_nonneg_of_le hw'
      (fun i => mul_le_of_le_one_right (hw i) (distance_sq hx hz i)) hs
    have H (n : ℕ) (hn : n ≤ 2 * #s) :=
      difference_error hz n (fun k hk => h k (by rw [card_insert_of_notMem hj]; omega))
    simp_rw [difference_heat hx hw hs, difference_model s u a b j hj] at H
    have Hi := ih (fun i hi => hu i (mem_insert_of_mem hi)) hw' hs' H
    rw [card_insert_of_notMem hj, pow_succ, mul_assoc]
    simpa only [w', prod_insert hj, mul_assoc] using Hi

/-- Recover a bound at a single measured point using separation only
from the other reference points. -/
theorem localize (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hu : ∀ j ∈ s, u j ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ i, 0 ≤ w i) (hs : Summable w) {a b : κ → ℝ} {ε : ℝ}
    (h : ∀ n ≤ 2 * #s, |heat x w n - model s u a b n| ≤ ε)
    (i : ι) {k : κ} (hk : k ∈ s) {δ : ℝ} (hd : 0 ≤ δ)
    (sep : ∀ j ∈ s, j ≠ k → δ ≤ |x i - u j|) :
    w i * ((x i - u k)^2 * (δ^2)^(#s - 1)) ≤ 4^#s * ε := by
  classical
  have hn (l : ι) : 0 ≤ w l * ∏ j ∈ s, (x l - u j)^2 :=
    mul_nonneg (hw l) (prod_nonneg fun _ _ => sq_nonneg _)
  have ht : Summable (fun l => w l * ∏ j ∈ s, (x l - u j)^2) :=
    Summable.of_nonneg_of_le hn (fun l => mul_le_of_le_one_right (hw l)
      (prod_le_one₀ (fun _ _ => sq_nonneg _)
        (fun j hj => distance_sq hx (hu j hj) l))) hs
  refine le_trans ?_ ((ht.le_tsum i (fun j _ => hn j)).trans (weighted s hx hu hw hs h))
  rw [← mul_prod_erase s _ hk, ← card_erase_of_mem hk, ← prod_const]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (hw i)
  apply prod_le_prod₀ (fun _ _ => sq_nonneg _)
  intro j hj
  rw [← sq_abs (x i - u j)]
  exact pow_le_pow_left₀ hd (sep j (mem_of_mem_erase hj) (mem_erase.mp hj).1) _

open Real

private lemma exp_lower {L E D : ℝ} (hL : E ≤ L) (hD : D ≤ E) :
    exp (-L) * (E - D) ≤ exp (-D) - exp (-E) := by
  refine (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hL))
    (sub_nonneg.mpr hD)).trans ?_
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (E-D)) (exp_pos (-E)).le
  rw [← exp_add, show -E + (E-D) = -D by ring] at h
  linarith

theorem energy (E D : ℝ) {L : ℝ} (hE : E ≤ L) (hD : D ≤ L) :
    exp (-L) * |E-D| ≤ |exp (-E) - exp (-D)| := by
  rcases le_total D E with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm]
    exact (exp_lower hE h).trans (le_abs_self _)
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact (exp_lower hD h).trans (le_abs_self _)

/-- Width of one measured spectral band. The error concerns ordinary
heat samples at times t through t + 2|s|. Separation is in heat weights
at time one, and L is a local upper bound for the two energies. -/
theorem width {E : ι → ℝ} {D : κ → ℝ} {ε L t δ : ℝ}
    (hE : ∀ i, 0 ≤ E i) (hD : ∀ j ∈ s, 0 ≤ D j)
    (ht : 0 ≤ t) (hs : Summable fun i => exp (-t*E i))
    {a b : κ → ℝ}
    (h : ∀ n : ℕ, n ≤ 2 * #s →
      |(∑' i, exp (-(t+n)*E i)) - model s (fun j => exp (-D j)) a b n| ≤ ε)
    (i : ι) {k : κ} (hk : k ∈ s) (h₁ : E i ≤ L) (h₂ : D k ≤ L)
    (hd : 0 ≤ δ)
    (sep : ∀ j ∈ s, j ≠ k → δ ≤ |exp (-E i) - exp (-D j)|) :
    exp (-(t+2)*L) * (E i-D k)^2 * (δ^2)^(#s - 1) ≤ 4^#s * ε := by
  let x := fun i => exp (-E i)
  let u := fun j => exp (-D j)
  let w := fun i => exp (-t * E i)
  have hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1 :=
    fun i => ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr (hE i))⟩
  have hu : ∀ j ∈ s, u j ∈ Set.Icc (0:ℝ) 1 :=
    fun j hj => ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr (hD j hj))⟩
  have H (n : ℕ) (hn : n ≤ 2 * #s) : |heat x w n - model s u a b n| ≤ ε := by
    have H' : heat x w n = ∑' i, exp (-(t+n)*E i) := by
      unfold heat w x
      apply tsum_congr
      intro j
      rw [← exp_nat_mul, ← exp_add]
      congr 1
      ring
    rw [H']
    exact h n hn
  have hw : exp (-t*L) ≤ w i :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left h₁ (neg_nonpos.mpr ht))
  have he := pow_le_pow_left₀ (mul_nonneg (exp_pos _).le (abs_nonneg _))
    (energy _ _ h₁ h₂) 2
  rw [mul_pow, sq_abs, sq_abs] at he
  refine le_trans ?_ (localize hx hu (fun _ => (exp_pos _).le) hs H i hk hd sep)
  rw [show -(t+2)*L = -t*L + 2*(-L) by ring, exp_add, two_mul, exp_add, ← sq,
    mul_assoc (exp (-t*L)), mul_assoc (exp (-t*L))]
  exact mul_le_mul hw (mul_le_mul_of_nonneg_right he (by positivity))
    (by positivity) (exp_pos _).le

end Mettapedia.Analysis.HeatBandEstimate
