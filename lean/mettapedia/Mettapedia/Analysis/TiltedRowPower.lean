import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# An exponential lower bound from a single row of a tilted trace

In a joint spectral sum the row eigenvalue and the closure tilt belong
to two different bases. The weights include squared overlaps between
the bases. A tangent inequality for even powers permits signed eigenvalues
and gives an explicit error controlled only by an exponential moment of
the tilt. No independence of the two arguments is needed.
-/

set_option autoImplicit false
noncomputable section

open Real Filter Topology
namespace Mettapedia.Analysis.TiltedRowPower

private theorem abs_sinh_le (v : ℝ) :
    |exp (v/2) - exp (-(v/2))| ≤ |v| * exp (|v|/2) := by
  have h (x : ℝ) : exp (x/2) - exp (-(x/2)) ≤ x * exp (x/2) := by
    have hu := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos (x/2)).le
    rw [← exp_add, show -x + x/2 = -(x/2) by ring] at hu
    linarith
  rcases le_total 0 v with hv|hv
  · rw [abs_of_nonneg hv, abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith)))]
    exact h v
  · rw [abs_of_nonpos hv, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith)))]
    simpa [neg_div] using h (-v)

private theorem exp_error (v : ℝ) :
    exp v ≤ 1 + v + v^2 * exp |v| := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_sinh_le v) 2
  rw [sq_abs, mul_pow, sq_abs, sq (exp _), ← exp_add,
    show |v|/2 + |v|/2 = |v| by ring] at h
  have hp : exp (v/2) ^ 2 = exp v := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have hn : exp (-(v/2)) ^ 2 = exp (-v) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have hc : exp (v/2) * exp (-(v/2)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  nlinarith [add_one_le_exp (-v)]

private theorem scaled_exp {k : ℝ} (hk : 1 ≤ k) (v : ℝ) :
    k * exp (v/k) ≤ k + v + exp (3*|v|)/k := by
  have hp : 0 < k := by linarith
  have hv : |v/k| ≤ |v| := by
    rw [abs_div, abs_of_pos hp]
    exact div_le_self (abs_nonneg _) hk
  have hu : v^2 * exp |v/k| ≤ exp (3*|v|) := by
    calc
      _ ≤ exp |v| ^ 2 * exp |v| := by
        rw [← sq_abs]
        gcongr
        linarith [add_one_le_exp |v|]
      _ = _ := by rw [sq, ← exp_add, ← exp_add]; congr 1; ring
  refine (mul_le_mul_of_nonneg_left (exp_error (v/k)) hp.le).trans ?_
  rw [show k * (1 + v/k + (v/k)^2 * exp |v/k|) =
    k + v + v^2 * exp |v/k| / k by field_simp]
  gcongr

/-- The tangent point depends on the tilt, but the coefficient of the
signed row value does not. -/
theorem point {k : ℕ} (hk : 0 < k) (he : Even (k + 1)) (b t x : ℝ) :
    exp b * (1 + (k+1 : ℝ) * (x-1) - (b-t) - exp (3*|b-t|)/k)
      ≤ exp t * x^(k+1) := by
  let a := (b-t) / k
  have hp := exp_pos a
  have h := one_add_mul_le_pow (show -2 ≤ |x|/exp a - 1 by
    linarith [div_nonneg (abs_nonneg x) hp.le]) (k+1)
  rw [add_sub_cancel, div_pow, he.pow_abs] at h
  push_cast at h
  have h' := (le_div_iff₀ (pow_pos hp (k+1))).mp h
  have ha : exp a ^ k = exp (b-t) := by
    rw [← exp_nat_mul]
    congr 1
    unfold a
    field_simp
  have heq : exp t * exp (b-t) = exp b := by rw [← exp_add]; congr 1; ring
  have h1 := mul_le_mul_of_nonneg_left h' (exp_pos t).le
  rw [pow_succ, ha, show exp t * ((1 + (↑k + 1 : ℝ) * (|x| / exp a - 1)) *
       (exp (b - t) * exp a)) =
      exp b * ((k + 1 : ℝ) * |x| - k * exp a) by
        rw [← heq]; field_simp; ring] at h1
  refine le_trans ?_ h1
  apply mul_le_mul_of_nonneg_left _ (exp_pos b).le
  have hl : (k : ℝ) * exp a ≤ k + (b-t) + exp (3*|b-t|)/k :=
    scaled_exp (by exact_mod_cast hk) _
  linarith [mul_le_mul_of_nonneg_left (le_abs_self x) (show (0:ℝ) ≤ k + 1 by positivity)]

/-- Joint weights may involve both the energy index and the row spectral
index. Only four scalar sums are required, also for infinite spectra. -/
theorem trace {ι : Type*} {k : ℕ} (hk : 0 < k) (he : Even (k + 1))
    (p t x : ι → ℝ) {B M G b : ℝ} (hp : ∀ i, 0 ≤ p i)
    (hn : HasSum p 1) (ht : HasSum (fun i => p i * t i) 0)
    (hx : HasSum (fun i => p i * x i) B)
    (hm : HasSum (fun i => p i * exp (3*|b-t i|)) M)
    (hg : HasSum (fun i => p i * (exp (t i) * x i^(k+1))) G) :
    exp b * (1 + (k+1 : ℝ) * (B-1) - b - M/k) ≤ G := by
  have h := (((hn.add ((hx.sub hn).mul_left (k + 1 : ℝ))).sub
    ((hn.mul_left b).sub ht)).sub (hm.div_const (k : ℝ))).mul_left (exp b)
  rw [mul_one, sub_zero] at h
  refine hasSum_le (fun i => ?_) h hg
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (point hk he b (t i) (x i)) (hp i))
  ring

/-- The order, the joint spectrum and the joint law can vary together.
A uniform exponential moment makes the explicit error tend to zero.
The tilted trace lower bound is exponential in the one-row response. -/
theorem limit {α : Type*} {l : Filter α} [l.NeBot] {ι : α → Type*}
    (p t x : ∀ a, ι a → ℝ) {k : α → ℕ} {B G M : α → ℝ} {C b g : ℝ}
    (hk : Tendsto k l atTop) (he : ∀ᶠ a in l, Even (k a + 1))
    (hB : Tendsto (fun a => (k a + 1 : ℝ) * (B a - 1)) l (𝓝 b))
    (hG : Tendsto G l (𝓝 g)) (hC : ∀ᶠ a in l, M a ≤ C)
    (hp : ∀ a i, 0 ≤ p a i)
    (hn : ∀ a, HasSum (p a) 1) (ht : ∀ a, HasSum (fun i => p a i * t a i) 0)
    (hx : ∀ a, HasSum (fun i => p a i * x a i) (B a))
    (hm : ∀ a, HasSum (fun i => p a i * exp (3*|b-t a i|)) (M a))
    (hg : ∀ a, HasSum (fun i => p a i * (exp (t a i) * x a i^(k a+1))) (G a)) :
    exp b ≤ g := by
  have hd : Tendsto (fun a => C / (k a : ℝ)) l (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hk).const_div_atTop C
  have h := (((hB.const_add 1).sub_const b).sub hd).const_mul (exp b)
  rw [add_sub_cancel_right, sub_zero, mul_one] at h
  refine le_of_tendsto_of_tendsto h hG ?_
  filter_upwards [hk.eventually (eventually_gt_atTop 0), he, hC] with a ha ha' hb
  refine le_trans ?_ (trace ha ha' (p a) (t a) (x a) (hp a)
    (hn a) (ht a) (hx a) (hm a) (hg a))
  apply mul_le_mul_of_nonneg_left _ (exp_pos b).le
  exact sub_le_sub_left (div_le_div_of_nonneg_right hb (Nat.cast_nonneg _)) _

end Mettapedia.Analysis.TiltedRowPower
