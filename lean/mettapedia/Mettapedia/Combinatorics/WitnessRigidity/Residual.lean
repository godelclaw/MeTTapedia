import Mettapedia.Combinatorics.WitnessRigidity.Marginals

/-!
# Extension counts and first moments

The alternating first-moment residual was proposed by TheLarkInn
(OpenGoat 74a4394d2ce5), following the ternary argument of anItalianGeek
(124cca0f2c22). Here it acts on arbitrary signed tables with low-order
marginals zero. A pivot specifies which bits are observed.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
variable {f : Finset ι → K} {Y y : Finset ι} {m : ℕ}
variable [DecidableEq K] {x : Finset ι} {i : ι}

/-- The extensions with nonzero mass. -/
def cell (f : Finset ι → K) (Y y : Finset ι) : Finset (Finset ι) :=
  (univ.filter fun x => f x ≠ 0).filter fun x => x ∩ Y = y

def weight (f : Finset ι → K) : ℕ := (univ.filter fun x => f x ≠ 0).card

@[simp] theorem mem_cell : x ∈ cell f Y y ↔ f x ≠ 0 ∧ x ∩ Y = y := by
  simp [cell]

omit [DecidableEq ι] in
theorem weight_pos : 0 < weight f ↔ ∃ x, f x ≠ 0 := by
  simp [weight, card_pos, Finset.Nonempty]

theorem sum_cell_card (f : Finset ι → K) (Y : Finset ι) :
    ∑ y ∈ Y.powerset, (cell f Y y).card = weight f := by
  exact (card_eq_sum_card_fiberwise (s := univ.filter fun x => f x ≠ 0)
    (t := Y.powerset) (f := fun x => x ∩ Y)
    (fun x _ => mem_powerset.mpr inter_subset_right)).symm

theorem face_mul (f g : Finset ι → K) (Y y : Finset ι) :
    face (fun x => f x * g x) Y y = ∑ x ∈ cell f Y y, f x * g x := by
  have e : cell f Y y = (univ.filter fun x : Finset ι => x ∩ Y = y).filter
      fun x => f x ≠ 0 := by ext; simp [and_comm]
  rw [e, sum_filter_of_ne]
  · rfl
  · intro x _ h hx
    apply h
    simp [hx]

theorem face_eq_sum (f : Finset ι → K) (Y y : Finset ι) :
    face f Y y = ∑ x ∈ cell f Y y, f x := by
  simpa using face_mul f (fun _ => 1) Y y

theorem Pivot.nonempty (p : Pivot f Y) (hy : y ⊆ Y) : (cell f Y y).Nonempty := by
  by_contra he
  exact p.face_ne hy (by rw [face_eq_sum, not_nonempty_iff_eq_empty.mp he, sum_empty])

theorem Pivot.minimum (p : Pivot f Y) : 2^Y.card ≤ weight f := by
  simpa [sum_cell_card] using
    (sum_le_sum (s := Y.powerset) (f := fun _ => 1) (g := fun y => (cell f Y y).card)
      fun _ hy => card_pos.mpr (p.nonempty (mem_powerset.mp hy)))

theorem Vanishes.minimum (h : Vanishes f m) (hf : 0 < weight f) : 2^m ≤ weight f := by
  obtain ⟨Y, p⟩ := exists_pivot (weight_pos.mp hf)
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (p.le h)).trans p.minimum

/-- Normalized signed average of a coordinate over all extensions. -/
def predict (f : Finset ι → K) (Y : Finset ι) (i : ι) (x : Finset ι) : K :=
  signed (fun z => f z * bit K i z) Y (x ∩ Y) / face f Y ∅

omit [DecidableEq K] in
theorem Pivot.predict_linear (p : Pivot f Y) (i : ι) : LinearForm (predict f Y i) := by
  let g := fun z => f z * bit K i z
  refine ⟨face g Y ∅ * (face f Y ∅)⁻¹,
    fun j => if j ∈ Y then -(face g (Y.erase j) ∅ * (face f Y ∅)⁻¹) else 0, ?_⟩
  intro x
  change signed g Y (x ∩ Y) / face f Y ∅ = _
  rw [(p.lower.mul_bit i).affine (by omega) inter_subset_right, div_eq_mul_inv, sub_mul,
    sum_ite_mem x Y (fun j => -(face g (Y.erase j) ∅ * (face f Y ∅)⁻¹)),
    sum_neg_distrib, sum_mul]
  exact sub_eq_add_neg _ _

omit [DecidableEq K] in
theorem predict_eq {x : Finset ι} (hx : x ∩ Y = y) (f : Finset ι → K) (i : ι) :
    predict f Y i x = predict f Y i y := by
  have hy : y ⊆ Y := hx ▸ inter_subset_right (s₁ := x) (s₂ := Y)
  simp only [predict, hx, inter_eq_left.mpr hy]

theorem Pivot.avg (p : Pivot f Y) (hy : y ⊆ Y) (i : ι) :
    predict f Y i y = (∑ x ∈ cell f Y y, f x * bit K i x) / face f Y y := by
  have hn : (-1 : K)^y.card ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  unfold predict
  rw [inter_eq_left.mpr hy, ← p.lower.constant le_rfl hy, signed, signed, face_mul,
    mul_div_mul_left _ _ hn]

theorem Pivot.predict_of_constant (p : Pivot f Y) (hy : y ⊆ Y) (i : ι) {b : K}
    (h : ∀ x ∈ cell f Y y, bit K i x = b) : predict f Y i y = b := by
  rw [p.avg hy, sum_congr rfl (g := fun x => f x * b)
    (fun x hx => by rw [h x hx]), ← sum_mul, ← face_eq_sum, mul_div_cancel_left₀ _ (p.face_ne hy)]

/-- Subtract the predictor and retain the original table's weight. -/
def residual (f : Finset ι → K) (Y : Finset ι) (i : ι) (x : Finset ι) : K :=
  f x * (bit K i x - predict f Y i x)

omit [DecidableEq K] in
theorem Pivot.residual_order (p : Pivot f Y) (i : ι) :
    Vanishes (residual f Y i) (Y.card - 1) :=
  p.lower.mul_linear ((LinearForm.bit K i).sub (p.predict_linear i))

theorem mem_residual :
    x ∈ cell (residual f Y i) Y y ↔ x ∈ cell f Y y ∧ bit K i x ≠ predict f Y i y := by
  simp only [mem_cell, residual, ne_eq, mul_eq_zero, sub_eq_zero, not_or]
  constructor
  · rintro ⟨⟨a,b⟩,e⟩
    exact ⟨⟨a,e⟩, by rwa [← predict_eq e]⟩
  · rintro ⟨⟨a,e⟩,b⟩
    exact ⟨⟨a, by rwa [predict_eq e]⟩,e⟩

theorem residual_subset (f : Finset ι → K) (Y y : Finset ι) (i : ι) :
    cell (residual f Y i) Y y ⊆ cell f Y y :=
  fun _ h => (mem_residual.mp h).1

theorem Pivot.residual_empty (p : Pivot f Y) (hy : y ⊆ Y) (i : ι)
    (hs : (cell f Y y).card ≤ 1) : cell (residual f Y i) Y y = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨h, hn⟩ := mem_residual.mp hx
  exact hn (p.predict_of_constant hy i (fun z hz => by rw [card_le_one_iff.mp hs hz h])).symm

theorem Pivot.cell_bound (p : Pivot f Y) (hy : y ⊆ Y) (i : ι) :
    (cell (residual f Y i) Y y).card + 2 ≤ 2 * (cell f Y y).card := by
  by_cases hs : (cell f Y y).card ≤ 1
  · rw [p.residual_empty hy i hs, card_empty]
    have := card_pos.mpr (p.nonempty hy)
    omega
  · have := card_le_card (residual_subset f Y y i)
    omega

theorem Pivot.residual_bound (p : Pivot f Y) (i : ι) :
    weight (residual f Y i) + 2 * 2^Y.card ≤ 2 * weight f := by
  have h := sum_le_sum (s := Y.powerset) (fun y hy => p.cell_bound (mem_powerset.mp hy) i)
  rw [sum_add_distrib, ← mul_sum, sum_cell_card, sum_cell_card, sum_const_nat (m := 2) (fun _ _ => rfl),
    card_powerset, mul_comm _ 2] at h
  exact h

theorem residual_pos_of_mem {z : Finset ι}
    (hx : x ∈ cell f Y y) (hz : z ∈ cell f Y y) (hne : bit K i x ≠ bit K i z) :
    0 < weight (residual f Y i) := by
  rw [weight_pos]
  by_contra hn
  have h (u) (hu : u ∈ cell f Y y) : bit K i u = predict f Y i y := by
    by_contra he
    exact hn ⟨u, (mem_cell.mp (mem_residual.mpr ⟨hu, he⟩)).1⟩
  exact hne ((h x hx).trans (h z hz).symm)

theorem exists_residual (h : 2^Y.card < weight f) :
    ∃ i, 0 < weight (residual f Y i) := by
  rw [← card_powerset, weight] at h
  obtain ⟨x, hx, z, hz, ne, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to h
    (f := fun x => x ∩ Y) (fun _ _ => mem_powerset.mpr inter_subset_right)
  have ex : ∃ i, bit K i x ≠ bit K i z := by
    by_contra! contra
    exact ne (ext_bit contra)
  obtain ⟨i, hi⟩ := ex
  exact ⟨i, residual_pos_of_mem (y := z ∩ Y) (mem_filter.mpr ⟨hx,e⟩)
    (mem_filter.mpr ⟨hz,rfl⟩) hi⟩

theorem pow_pred (m : ℕ) : 2^m ≤ 2 * 2^(m-1) := by
  rw [mul_comm, ← pow_succ]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

theorem Pivot.gap (p : Pivot f Y) : weight f = 2^Y.card ∨ 5 * 2^Y.card ≤ 4 * weight f := by
  rcases p.minimum.eq_or_lt with he|hl
  · exact Or.inl he.symm
  obtain ⟨i, hi⟩ := exists_residual hl
  have h := (p.residual_order i).minimum hi
  have := p.residual_bound i
  have := pow_pred Y.card
  omega

/-- Gap above minimum support, with an arbitrary lower bound on the order. -/
theorem Vanishes.gap (h : Vanishes f m) :
    weight f = 0 ∨ weight f = 2^m ∨ 5 * 2^m ≤ 4 * weight f := by
  rcases Nat.eq_zero_or_pos (weight f) with e|hf
  · exact Or.inl e
  obtain ⟨Y, p⟩ := exists_pivot (weight_pos.mp hf)
  rcases (p.le h).eq_or_lt with e|hl
  · exact Or.inr (e.symm ▸ p.gap)
  · have he := Nat.pow_le_pow_right (by decide : 0 < 2) (show m+1 ≤ Y.card from hl)
    rw [pow_succ] at he
    have := p.minimum
    omega

end Mettapedia.Combinatorics.WitnessRigidity
