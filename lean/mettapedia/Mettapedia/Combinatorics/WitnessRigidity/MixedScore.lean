import Mettapedia.Combinatorics.WitnessRigidity.TernaryScore

/-!
# A bias bound for functions with bilinear interactions

We allow arbitrary functions on the two sides. After subtracting
two rows, the difference must be affine in the column variables.
Only the bilinear term contributes to its slopes.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace QuadraticCut

variable {ι : Type*} [DecidableEq ι] {X Y S T x y : Finset ι}
    {a : ι → ι → F} {i j : ι} {d : ι → F}
variable {f g : Finset ι → F} {u : Finset ι → F} {z : Finset ι}

/-- A difference of rows has a constant part determined by u,
and a linear part with coefficient matrix a. -/
def Cross (X Y : Finset ι) (f u : Finset ι → F) (a : ι → ι → F) :=
  ∀ x ⊆ X, ∀ z ⊆ X, ∀ y ⊆ Y, f (x ∪ y) - f (z ∪ y) =
    u x - u z + ∑ j ∈ y, (read a x j - read a z j)

def diffSum (Y : Finset ι) (f : Finset ι → F) (x z : Finset ι) :=
  ∑ y ∈ Y.powerset, score (f (x ∪ y) - f (z ∪ y))

theorem Cross.row (h : Cross X Y f u a) (sub : T ⊆ Y) (hz : z ⊆ X) (hx : x ⊆ X) :
    (2:ℤ)^T.card * diffSum Y f x z ≤
      2 * 2^Y.card * 2^(T.filter fun j => read a x j = read a z j).card := by
  rw [diffSum,sum_congr rfl (fun y hy => congrArg score (h x hx z hz y (mem_powerset.mp hy)))]
  simpa only [sub_eq_zero] using restricted_score sub
    (fun j => read a x j - read a z j) (u x - u z)

theorem Cross.average (h : Cross X Y f u a) (sub : T ⊆ Y) (free : Free a X T)
    (hz : z ⊆ X) :
    (2:ℤ)^T.card * 2^T.card * (∑ x ∈ X.powerset, diffSum Y f x z) ≤
      2 * 2^Y.card * 2^X.card * 3^T.card := by
  have b := sum_le_sum (s := X.powerset)
    (fun x hx => h.row sub hz (mem_powerset.mp hx))
  rw [← mul_sum,← mul_sum] at b
  have t : (∑ x ∈ X.powerset, (2:ℤ)^(T.filter fun j => read a x j = read a z j).card) *
      2^T.card ≤ 2^X.card * 3^T.card := by exact_mod_cast free.agreement (read a z)
  have m := mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ (2:ℤ)^T.card)
  have n := mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ 2 * (2:ℤ)^Y.card)
  linarith

theorem Cross.total (h : Cross X Y f u a) (sub : T ⊆ Y) (free : Free a X T) :
    (4:ℤ)^T.card * (∑ x ∈ X.powerset, ∑ z ∈ X.powerset, diffSum Y f x z) ≤
      2 * 2^Y.card * (2^X.card)^2 * 3^T.card := by
  have b := sum_le_sum (s := X.powerset)
    (fun z hz => h.average sub free (mem_powerset.mp hz))
  rw [← mul_sum,sum_const,card_powerset,nsmul_eq_mul] at b
  push_cast at b
  rw [sum_comm,show (4:ℤ) = 2*2 by decide,mul_pow]
  linarith

theorem cauchy {α : Type*} (A : Finset α) (s : α → ℤ) :
    (∑ i ∈ A, s i)^2 ≤ A.card * ∑ i ∈ A, (s i)^2 := by
  have e (i j) : 2*s i*s j ≤ (s i)^2 + (s j)^2 := by nlinarith [sq_nonneg (s i-s j)]
  have t := sum_le_sum (s := A) (fun i _ =>
    sum_le_sum (s := A) (fun j _ => e i j))
  simp only [← mul_sum,← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul] at t
  linarith

def test (X Y : Finset ι) (f : Finset ι → F) :=
  ∑ y ∈ Y.powerset, ∑ x ∈ X.powerset, score (f (x ∪ y))

theorem collision_sum (X Y : Finset ι) (f : Finset ι → F) :
    (test X Y f)^2 ≤
      2^Y.card * (2 * ∑ x ∈ X.powerset, ∑ z ∈ X.powerset, diffSum Y f x z) := by
  apply (cauchy Y.powerset (fun y => ∑ x ∈ X.powerset, score (f (x ∪ y)))).trans
  rw [card_powerset]
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have e := sum_le_sum (s := Y.powerset) fun y _ =>
    collision X.powerset (fun x => f (x ∪ y))
  rw [← mul_sum,sum_comm (s := Y.powerset) (t := X.powerset)] at e
  apply e.trans_eq
  congr 1
  apply sum_congr rfl
  intro x _
  exact sum_comm

/-- If r = |T| rows are independent then the square of the normalized
ternary score is at most four times (3/4)^r. -/
theorem Cross.bias (h : Cross X Y f u a) (sub : T ⊆ Y) (free : Free a X T) :
    (4:ℤ)^T.card * (test X Y f)^2 ≤ 4 * (2^X.card * 2^Y.card)^2 * 3^T.card := by
  have l := mul_le_mul_of_nonneg_left (collision_sum X Y f) (by positivity : 0 ≤ (4:ℤ)^T.card)
  have r := mul_le_mul_of_nonneg_left (h.total sub free) (by positivity : 0 ≤ (2:ℤ)^Y.card)
  linarith

end QuadraticCut

end Mettapedia.Combinatorics.WitnessRigidity
