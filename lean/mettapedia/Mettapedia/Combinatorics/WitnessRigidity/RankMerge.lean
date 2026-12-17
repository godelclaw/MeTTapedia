import Mettapedia.Combinatorics.WitnessRigidity.RankLoss

/-!
# Combining the two branch estimates

Take the branch of smaller dimension. Its missing directions
reappear with a higher relative order on the other branch. If
both ranks are two, use both kernels at that higher order.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Filtration

variable {s t a b r m j u v : ℕ}

theorem price_combine {c d : ℚ} (h : 2 * price r ≤ c+d)
    (lo : c * (2^j * 2^m) + 2^m ≤ (u : ℚ)) (hi : d * (2^j * 2^m) + 2^m ≤ (v : ℚ)) :
    Pays r j (m+1) (u+v) := by
  have e := mul_le_mul_of_nonneg_right h (show (0:ℚ) ≤ 2^j * 2^m by positivity)
  rw [Pays,pow_succ _ m,Nat.cast_add]
  linarith

theorem Pays.higher (h : Pays r (j+1) m u) :
    2 * price r * (2^j * 2^m) + 2^m ≤ (u : ℚ) := by
  rw [Pays,pow_succ _ j] at h
  linarith

theorem price_join (big : 4 ≤ r) (le : s ≤ t) (sa : s+a = r) (tb : t+b = r)
    (x : Pays s j m u) (y : Pays t j m v)
    (k : Pays a (j+1) m v) (l : Pays b (j+1) m u)
    (lift : 3 ≤ t → 1 ≤ a → a ≤ 2 → ((3+a)*2^j + 4)*2^m ≤ 4*v) :
    Pays r j (m+1) (u+v) := by
  by_cases z : a = 0
  · rw [show s = r by omega] at x
    rw [show t = r by omega] at y
    exact price_combine (le_of_eq (two_mul _)) x y
  by_cases large : 3 ≤ a
  · rw [← sa]
    exact price_combine (price_big large (by omega)) x k.higher
  by_cases dim : 3 ≤ t
  · have d : ((3+(a:ℚ))*2^j + 4)*2^m ≤ 4*v := by
      exact_mod_cast lift dim (by omega) (by omega)
    rw [← sa]
    apply price_combine (price_little (by omega) (by omega) (by omega)) x
    linarith
  have h : 2 * price r ≤ 2 * price b + 2 * price a := by
    rw [show b = 2 by omega,show a = 2 by omega,price_small (r := 2) (by decide)]
    norm_num
    linarith [price_lt r]
  exact price_combine h l.higher k.higher

end Filtration

end Mettapedia.Combinatorics.WitnessRigidity
