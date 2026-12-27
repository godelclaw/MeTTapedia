import Mettapedia.Combinatorics.WitnessRigidity.SignedMarginalMobius

/-!
# Closed form for the norm of the degree cutoff
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
open Finset LocalDistribution
open scoped Classical

variable {V A M : Type*} [Fintype V] [DecidableEq V] [Fintype A] [AddCommGroup M]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → M}

noncomputable section

variable {F : Visible V} {p q : Data V A M}
variable {H : Visible V} {u v : (V → A) → M} {e : V → A}

omit [Fintype V] [DecidableEq V] in
theorem alternating {k : ℕ} (h : k < t.card) :
    (∑ u ∈ t.powerset, if u.card ≤ k then (-1 : ℤ) ^ u.card else 0) =
      (-1 : ℤ) ^ k * ((t.card - 1).choose k : ℤ) := by
  have he : (range (t.card + 1)).filter (fun j => j ≤ k) = range (k + 1) := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [sum_powerset_apply_card (fun j => if j ≤ k then (-1 : ℤ) ^ j else 0)]
  simp only [nsmul_eq_mul',ite_mul,zero_mul]
  rw [← sum_filter,he]
  have hh := Int.alternating_sum_range_choose_eq_choose (n := t.card - 1) (m := k)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ t.card)] at hh

theorem radius_coefficient {k : ℕ} (hk : k < Fintype.card V) (hs : s.card ≤ k) :
    coefficient (radius k) s =
      (-1 : ℤ) ^ (k - s.card) * ((Fintype.card V - s.card - 1).choose (k - s.card) : ℤ) := by
  have he : (univ \ s).card = Fintype.card V - s.card := by
    rw [card_sdiff_of_subset (subset_univ s),card_univ]
  rw [mobius,← he,← alternating (show k - s.card < (univ \ s).card by omega)]
  apply sum_congr rfl
  intro u hu
  have hd : Disjoint s u := disjoint_left.mpr fun _ hi hj =>
    (mem_sdiff.mp ((mem_powerset.mp hu) hj)).2 hi
  have hr : radius k (s ∪ u) ↔ u.card ≤ k - s.card := by
    rw [radius,card_union_of_disjoint hd]
    omega
  simp only [hr]

def radiusPrice (n k : ℕ) : ℤ := ∑ j ∈ range (k + 1),
  (n.choose j : ℤ) * ((n - j - 1).choose (k - j) : ℤ)

omit [DecidableEq V] in
theorem fold_card {k : ℕ} (hk : k ≤ Fintype.card V) (f : ℕ → ℤ) :
    (∑ s : Finset V, if s.card ≤ k then f s.card else 0) =
      ∑ j ∈ range (k + 1), ((Fintype.card V).choose j : ℤ) * f j := by
  have he : (range (Fintype.card V + 1)).filter (fun j => j ≤ k) = range (k + 1) := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  have ht := sum_powerset_apply_card (x := (univ : Finset V)) (fun j => if j ≤ k then f j else 0)
  rw [powerset_univ,card_univ] at ht
  simp only [nsmul_eq_mul,mul_ite,mul_zero] at ht
  rwa [← sum_filter (p := fun j : ℕ => j ≤ k),he] at ht

theorem radius_price {k : ℕ} (hk : k < Fintype.card V) :
    price (radius k : Visible V) = radiusPrice (Fintype.card V) k := by
  unfold radiusPrice price
  rw [← fold_card hk.le (fun j => ((Fintype.card V - j - 1).choose (k - j) : ℤ))]
  apply sum_congr rfl
  intro s _
  split
  · next hs => simp [radius_coefficient hk hs,abs_mul,abs_pow]
  · next hs => rw [zero_off (lower_radius _) hs,abs_zero]

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
