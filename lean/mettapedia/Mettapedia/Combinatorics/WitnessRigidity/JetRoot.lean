import Mettapedia.Combinatorics.WitnessRigidity.JetMass

/-!
# Recovering one Taylor coefficient per trit
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Jet
open Finset Polynomial
open scoped Classical

theorem root_term (q : Polynomial F) (z : q ≠ 0) (t : F) :
    (taylor t q).coeff (rootMultiplicity t q) ≠ 0 := by
  let k := rootMultiplicity t q
  have eq : ∀ j : ℕ, (X - C t)^j ∣ q ↔ X^j ∣ taylor t q := by
    intro j
    rw [← map_dvd_iff (taylorEquiv t)]
    rw [map_pow, map_sub]
    change (taylor t X - taylor t (C t))^j ∣ taylor t q ↔ _
    rw [taylor_X, taylor_C, add_sub_cancel_right]
  have low := X_pow_dvd_iff.mp ((eq k).mp ((le_rootMultiplicity_iff z).mp le_rfl))
  have top := (rootMultiplicity_le_iff z t k).mp le_rfl
  rw [eq,X_pow_dvd_iff] at top
  intro u
  apply top
  intro i h
  rcases Nat.lt_succ_iff.mp h |>.eq_or_lt with rfl|e
  · exact u
  exact low _ e

theorem scalar_test {Y : Type*} (q : Polynomial F) (z : q ≠ 0)
    (f : F → Y) (w : Y → ℚ)
    (h : ∀ i j, (taylor i q).coeff j ≠ 0 → pay j ≤ w (f i)) :
    (#(univ.image f) : ℚ) * rate q.natDegree ≤ ∑ y ∈ univ.image f, w y := by
  have d : ∑ i, rootMultiplicity i q ≤ q.natDegree := by
    have v := Multiset.sum_count_eq_card (s := univ) (m := q.roots) (by simp)
    simp_rw [Polynomial.count_roots] at v
    exact v.le.trans (card_roots' _)
  exact (mul_le_mul_of_nonneg_left (rate_anti d) (Nat.cast_nonneg _)).trans
    (scalar f w _ fun i => h i _ (root_term q z i))

end Mettapedia.Combinatorics.WitnessRigidity.Jet
