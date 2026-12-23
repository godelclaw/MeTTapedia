import Mettapedia.Combinatorics.WitnessRigidity.MomentPriceExtremal

/-!
# Equivalence of raw moments and testing by low degree polynomials
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MomentPrice
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
variable {A : Type*} [DecidableEq A] {s : Finset A} {v u : A → ℝ} {k : ℕ}
variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {f : X → A} {g : Y → A}
open CompletionMoment
def data (k : ℕ) (p : X → ℝ) (f : X → A) (v : A → ℝ) (j : Fin (k+1)) :=
  mean p (fun x => v (f x) ^ j.val)

def predict (k : ℕ) (P : Polynomial ℝ) (m : Fin (k+1) → ℝ) :=
  ∑ i, P.coeff i.val * m i

omit [DecidableEq A] in
theorem evaluate (p : X → ℝ) (f : X → A) (v : A → ℝ)
    {P : Polynomial ℝ} (hd : P.natDegree ≤ k) :
    predict k P (data k p f v) = mean p (fun x => P.eval (v (f x))) := by
  have he (x : ℝ) : P.eval x = ∑ i : Fin (k+1), P.coeff i.val * x ^ i.val := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd),← Fin.sum_univ_eq_sum_range]
  simp only [mean,predict,data,he,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => by ring

omit [DecidableEq A] in
theorem agree_iff : Agree k p q f g v ↔ data k p f v = data k q g v := by
  constructor
  · intro hm
    funext j
    have hh := sub_eq_zero.mp (hm (Polynomial.X ^ j.val) (by
      simpa using Nat.le_of_lt_succ j.isLt))
    simpa [data,Function.comp_def] using hh
  intro he P hd
  exact sub_eq_zero.mpr ((evaluate p f v hd).symm.trans
    ((congrArg (predict k P) he).trans (evaluate q g v hd)))

omit [DecidableEq A] in
theorem accuracy (hp : Law p) (h : ∀ x, f x ∈ s)
    {P : Polynomial ℝ} (hd : P.natDegree ≤ k)
    {ε : ℝ} (ha : ∀ i ∈ s, |u i - P.eval (v i)| ≤ ε) :
    |mean p (u ∘ f) - predict k P (data k p f v)| ≤ ε := by
  rw [evaluate _ _ _ hd,← mean_sub,mean]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ x, p x * ε := sum_le_sum fun x _ => by
      rw [abs_mul,abs_of_nonneg (hp.nn x)]
      exact mul_le_mul_of_nonneg_left (ha _ (h x)) (hp.nn x)
    _ = ε := mean_const hp _

end Mettapedia.Combinatorics.WitnessRigidity.MomentPrice
