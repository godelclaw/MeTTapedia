import Mettapedia.Combinatorics.WitnessRigidity.Residual

/-!
# Detecting variation by second moments

Summing out coordinates preserves the order of vanishing. After taking
a first-moment residual one may therefore test a second bit and project
back to the observed coordinates at a total cost of two orders.

On a double fibre this signed covariance is nonzero exactly when both
bits vary. Larger fibres can have cancellations, a distinction needed
for the stability argument.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
variable {f : Finset ι → K} {Y y : Finset ι} {m : ℕ}
variable {i j : ι}

theorem face_project (f : Finset ι → K) (Y S : Finset ι) :
    face (face f Y) S ∅ = face f (Y ∩ S) ∅ := by
  unfold face
  rw [sum_filter, sum_filter (fun x => x ∩ (Y ∩ S) = ∅),
    ← sum_fiberwise univ (fun x : Finset ι => x ∩ Y)
      (fun x => if x ∩ (Y ∩ S) = ∅ then f x else 0)]
  apply sum_congr rfl
  intro z _
  have swap := sum_ite_irrel (z ∩ S = ∅)
    (univ.filter fun x : Finset ι => x ∩ Y = z) f (fun _ => 0)
  rw [sum_const_zero] at swap
  rw [← swap]
  apply sum_congr rfl
  intro x hx
  rw [← inter_assoc, (mem_filter.mp hx).2]

/-- Marginalization preserves all vanishing tests of the given order. -/
theorem Vanishes.project (h : Vanishes f m) (Y : Finset ι) :
    Vanishes (face f Y) m := by
  intro S hs
  rw [face_project]
  exact h _ (lt_of_le_of_lt (card_le_card inter_subset_right) hs)

/-- Unnormalized conditional covariance of coordinates i and j. -/
def cov (f : Finset ι → K) (Y : Finset ι) (i j : ι) (y : Finset ι) : K :=
  face (fun x => residual f Y i x * bit K j x) Y y

theorem Pivot.cov_order (p : Pivot f Y) (i j : ι) :
    Vanishes (cov f Y i j) (Y.card - 2) := by
  have h := ((p.residual_order i).mul_bit j).project Y
  rw [Nat.sub_sub] at h
  exact h

variable [DecidableEq K]

omit [DecidableEq K] in
theorem face_zero_outside (f : Finset ι → K) (h : ¬ y ⊆ Y) : face f Y y = 0 := by
  apply sum_eq_zero
  intro x hx
  exfalso
  exact h ((mem_filter.mp hx).2 ▸ inter_subset_right (s₁ := x) (s₂ := Y))

theorem sum_presence (f : Finset ι → K) (Y : Finset ι) (h : ∀ y, ¬ y ⊆ Y → f y = 0) :
    ∑ y ∈ Y.powerset, (if f y ≠ 0 then 1 else 0 : ℕ) = weight f := by
  rw [← card_filter]
  unfold weight
  congr 1
  ext y
  simp only [mem_filter, mem_univ, true_and, mem_powerset]
  exact and_iff_right_of_imp fun hy => by by_contra hn; exact hy (h y hn)

theorem Pivot.centered (p : Pivot f Y) (hy : y ⊆ Y) (i : ι) :
    face (residual f Y i) Y y = 0 := by
  unfold residual
  rw [face_mul]
  have aux (x) (hx : x ∈ cell f Y y) :
      f x * (bit K i x - predict f Y i x) =
        f x * bit K i x - f x * predict f Y i y := by
    rw [predict_eq (mem_cell.mp hx).2, mul_sub]
  rw [sum_congr rfl aux, sum_sub_distrib, ← sum_mul, ← face_eq_sum,
    p.avg hy, mul_div_cancel₀ _ (p.face_ne hy), sub_self]

theorem Pivot.no_single_residual (p : Pivot f Y) (hy : y ⊆ Y) (i : ι) :
    (cell (residual f Y i) Y y).card ≠ 1 := by
  intro he
  obtain ⟨x, hx⟩ := card_eq_one.mp he
  have hx' : x ∈ cell (residual f Y i) Y y := by rw [hx]; simp
  have h := p.centered hy i
  rw [face_eq_sum, hx, sum_singleton] at h
  exact (mem_cell.mp hx').1 h

theorem cov_eq_sum (f : Finset ι → K) (Y y : Finset ι) (i j : ι) :
    cov f Y i j y = ∑ x ∈ cell (residual f Y i) Y y, residual f Y i x * bit K j x :=
  face_mul ..

theorem Pivot.cov_diagonal (p : Pivot f Y) (hy : y ⊆ Y) (i : ι) :
    cov f Y i i y = (1 - predict f Y i y) * (face f Y y * predict f Y i y) := by
  have h : (fun x => residual f Y i x * bit K i x) =
      fun x => f x * ((bit K i x - predict f Y i x) * bit K i x) := by
    funext x; simp only [residual, mul_assoc]
  unfold cov
  rw [h, face_mul]
  have aux (x) (hx : x ∈ cell f Y y) :
      f x * ((bit K i x - predict f Y i x) * bit K i x) =
        (1 - predict f Y i y) * (f x * bit K i x) := by
    rw [predict_eq (mem_cell.mp hx).2]
    rcases bit_eq_zero_or_one K i x with e|e <;> rw [e] <;> ring
  rw [sum_congr rfl aux, ← mul_sum, p.avg hy, mul_div_cancel₀ _ (p.face_ne hy)]

theorem Pivot.cov_ne_iff (p : Pivot f Y) (hy : y ⊆ Y) (i : ι) :
    cov f Y i i y ≠ 0 ↔ predict f Y i y ≠ 0 ∧ predict f Y i y ≠ 1 := by
  rw [p.cov_diagonal hy]
  simp only [ne_eq, mul_eq_zero, sub_eq_zero, not_or]
  rw [and_iff_right (p.face_ne hy), and_comm, eq_comm (a := (1:K))]

theorem Pivot.residual_full (p : Pivot f Y) (hy : y ⊆ Y) (h : cov f Y i i y ≠ 0) :
    cell (residual f Y i) Y y = cell f Y y := by
  obtain ⟨h₀,h₁⟩ := (p.cov_ne_iff hy i).mp h
  ext x
  rw [mem_residual]
  rcases bit_eq_zero_or_one K i x with e|e
  · simp [e, Ne.symm h₀]
  · simp [e, Ne.symm h₁]

theorem cov_zero_left (h : (cell (residual f Y i) Y y).card = 0) (j : ι) :
    cov f Y i j y = 0 := by
  rw [cov_eq_sum, card_eq_zero.mp h, sum_empty]

theorem Pivot.cov_zero_right (p : Pivot f Y) (hy : y ⊆ Y)
    (h : (cell (residual f Y j) Y y).card = 0) (i : ι) : cov f Y i j y = 0 := by
  have hc (x) (hx : x ∈ cell (residual f Y i) Y y) :
      bit K j x = predict f Y j y := by
    by_contra hn
    have hu := mem_residual.mpr ⟨residual_subset _ _ _ _ hx, hn⟩
    rw [card_eq_zero.mp h] at hu
    exact notMem_empty _ hu
  rw [cov_eq_sum, sum_congr rfl (g := fun x => residual f Y i x * predict f Y j y)
    (fun x hx => by rw [hc x hx]), ← sum_mul, ← face_eq_sum, p.centered hy, zero_mul]

theorem Pivot.double_cov (p : Pivot f Y) (hy : y ⊆ Y) (hc : (cell f Y y).card = 2)
    (hi : 0 < (cell (residual f Y i) Y y).card)
    (hj : 0 < (cell (residual f Y j) Y y).card) : cov f Y i j y ≠ 0 := by
  have h := p.no_single_residual hy i
  have e := eq_of_subset_of_card_le (residual_subset f Y y i) (by omega)
  obtain ⟨x, z, ne, he⟩ := card_eq_two.mp hc
  have hx : x ∈ cell (residual f Y i) Y y := by simp [e, he]
  have hz : z ∈ cell (residual f Y i) Y y := by simp [e, he]
  have different : bit K j x ≠ bit K j z := by
    intro same
    have av : predict f Y j y = bit K j z := by
      apply p.predict_of_constant hy
      rw [he]
      simp [same]
    obtain ⟨u,hu⟩ := card_pos.mp hj
    obtain ⟨hu,hn⟩ := mem_residual.mp hu
    rw [he] at hu
    simp only [mem_insert, mem_singleton] at hu
    apply hn
    rw [av]
    rcases hu with rfl|rfl
    · exact same
    · rfl
  rw [cov_eq_sum, e, he, sum_pair ne]
  have nx := (mem_cell.mp hx).1
  have nz := (mem_cell.mp hz).1
  rcases bit_eq_zero_or_one K j x with h₁|h₁ <;>
    rcases bit_eq_zero_or_one K j z with h₂|h₂ <;> simp_all only [mul_zero,
      mul_one, zero_add, add_zero, ne_eq, not_true_eq_false, not_false_eq_true]

theorem exists_active (hc : 1 < (cell f Y y).card) :
    ∃ i, 0 < (cell (residual f Y i) Y y).card := by
  obtain ⟨x,hx,z,hz,hn⟩ := one_lt_card.mp hc
  by_contra! h
  have eq (u) (hu : u ∈ cell f Y y) (i : ι) : bit K i u = predict f Y i y := by
    by_contra ne
    exact (h i).not_gt (card_pos.mpr ⟨u,mem_residual.mpr ⟨hu,ne⟩⟩)
  exact hn (ext_bit fun i => (eq x hx i).trans (eq z hz i).symm)

end Mettapedia.Combinatorics.WitnessRigidity
