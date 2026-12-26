import Mettapedia.Combinatorics.WitnessRigidity.PowerElementaryWidth
import Mathlib.Algebra.Field.ZMod

/-!
# Exact width and border width in every variable order
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PowerElementary
open Finset PrefixRank
open scoped Classical

variable {n m q k r : ℕ}

open MvPolynomial
variable (K : Type*) [Field K] {w : ℕ}

theorem exact_width (hn : 0 < n) (hk : k ≤ n) (hr : 0 < r) (hw : 0 < w) :
    AnyDegree (target K n k r) w ↔ width K n k r ≤ w := by
  rw [any_iff (box K n k r),realizes_iff hn hw,bounded K hk hr hw]

theorem border_width (hn : 0 < n) (hk : k ≤ n) (hr : 0 < r) (hw : 0 < w) :
    PolynomialBorder (target K n k r) w ↔ width K n k r ≤ w := by
  rw [polynomialBorder_iff hn hw (box K n k r),bounded K hk hr hw]

theorem all_orders (hn : 0 < n) (hk : k ≤ n) (hr : 0 < r) (hw : 0 < w)
    (σ : Equiv.Perm (Fin n)) :
    (AnyDegree (rename σ (target K n k r)) w ↔ width K n k r ≤ w) ∧
    (PolynomialBorder (rename σ (target K n k r)) w ↔ width K n k r ≤ w) := by
  rw [symmetric K n k r σ]
  exact ⟨exact_width K hn hk hr hw,border_width K hn hk hr hw⟩

theorem rank_formula (m q k r : ℕ) (hr : 2 ≤ r) (hm : 1 ≤ m) (hq : 1 ≤ q)
    (hk : k ≤ m+q) :
    Matrix.rank (fun (a : Fin m → Fin (r+2)) (b : Fin q → Fin (r+2)) =>
      (esymm (Fin (m+q)) K k * psum (Fin (m+q)) K r).coeff
        (Finsupp.equivFunOnFinite.symm (fun j => ((Fin.append a b j : Fin (r+2)) : ℕ)))) =
      2 * (min k m + 1 - (k-q)) := by
  change (actual K m q k r).rank = _
  rw [by_degree K k hm hq (by omega),larger K hm hq hk hr]
  omega

theorem square_rank (hm : 0 < m) (hq : 0 < q) :
    (actual K m q 1 1).rank = 2 + tick ((2 : K) ≠ 0) := by
  rw [by_degree K 1 hm hq (by omega),small K hm hq]

theorem two_variables :
    (actual ℚ 1 1 1 1).rank = 3 ∧ (actual (ZMod 2) 1 1 1 1).rank = 2 ∧
    (actual ℚ 1 1 1 2).rank = 4 := by
  have two : (2 : ZMod 2) = 0 := by decide
  constructor
  · rw [square_rank ℚ (m := 1) (q := 1) (by decide) (by decide)]
    norm_num [tick]
  constructor
  · rw [square_rank (ZMod 2) (m := 1) (q := 1) (by decide) (by decide)]
    simp [tick,two]
  · exact rank_formula ℚ 1 1 1 2 (by decide) (by decide) (by decide) (by decide)

end Mettapedia.Combinatorics.WitnessRigidity.PowerElementary
