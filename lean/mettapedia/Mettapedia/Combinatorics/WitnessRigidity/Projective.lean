import Mettapedia.Combinatorics.WitnessRigidity.Characteristic

/-!
# Projective uniqueness on small supports

Two independent order-m tables need at least three halves of the minimum
for their union. This is the second generalized weight bound on the cube.
Cancel one pivot and count the remaining hits on non-singleton cells.
The argument applies to infinite fields as well.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K]
  {f g h : Finset ι → K} {Y y x z : Finset ι} {i j : ι}
variable {S : Finset ι} {m d : ℕ}

def hits (f : Finset ι → K) := univ.filter fun x => f x ≠ 0

omit [DecidableEq ι] in
theorem mem_hits : x ∈ hits f ↔ f x ≠ 0 := by simp [hits]

variable {A : Finset (Finset ι)}

theorem Pivot.cancel_bound (p : Pivot f Y) (hf : hits f ⊆ A) (hg : hits g ⊆ A)
    (hz : ∀ y ⊆ Y, face g Y y = 0) : weight g + 2 * 2^Y.card ≤ 2 * A.card := by
  let B (y : Finset ι) := A.filter fun x => x ∩ Y = y
  have he (y) (hy : y ∈ Y.powerset) :
      (cell g Y y).card + 2 ≤ 2 * (B y).card := by
    have hc : cell g Y y ⊆ B y := fun x hx =>
      mem_filter.mpr ⟨hg (mem_hits.mpr (mem_cell.mp hx).1), (mem_cell.mp hx).2⟩
    have hn : (B y).Nonempty := by
      obtain ⟨x,hx⟩ := p.nonempty (mem_powerset.mp hy)
      exact ⟨x,mem_filter.mpr ⟨hf (mem_hits.mpr (mem_cell.mp hx).1), (mem_cell.mp hx).2⟩⟩
    have hne : (cell g Y y).card ≠ 1 := by
      intro h
      obtain ⟨x,hx⟩ := card_eq_one.mp h
      have hh := hz y (mem_powerset.mp hy)
      rw [face_eq_sum,hx,sum_singleton] at hh
      exact (mem_cell.mp (show x ∈ cell g Y y by rw [hx]; simp)).1 hh
    have := card_pos.mpr hn
    have := card_le_card hc
    omega
  have hs : ∑ y ∈ Y.powerset, (B y).card = A.card :=
    (card_eq_sum_card_fiberwise (s := A) (t := Y.powerset) (f := fun x => x ∩ Y)
      (fun _ _ => mem_powerset.mpr inter_subset_right)).symm
  have h := sum_le_sum he
  rw [sum_add_distrib, ← mul_sum, sum_cell_card, hs,
    sum_const_nat (m := 2) (fun _ _ => rfl), card_powerset, mul_comm _ 2] at h
  exact h

theorem Pivot.projective (p : Pivot f Y) (hf : hits f ⊆ A) (hg : hits g ⊆ A)
    (ho : Vanishes g Y.card) (hs : 2 * A.card < 3 * 2^Y.card) :
    ∃ c : K, ∀ x, g x = c * f x := by
  let c := face g Y ∅ / face f Y ∅
  let r (x) := g x - c * f x
  have hr : Vanishes r Y.card := ho.sub (p.lower.scale c)
  have hc : face r Y ∅ = 0 := by
    unfold r face
    rw [sum_sub_distrib,← mul_sum]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ p.detects).symm
  have hz (y) (hy : y ⊆ Y) : face r Y y = 0 := by
    have e := hr.constant (le_refl _) hy
    rw [hc,signed] at e
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have sub : hits r ⊆ A := by
    intro x hx
    by_contra hn
    have h₁ : f x = 0 := by_contra fun h => hn (hf (mem_hits.mpr h))
    have h₂ : g x = 0 := by_contra fun h => hn (hg (mem_hits.mpr h))
    exact mem_hits.mp hx (by simp [r,h₁,h₂])
  have hb := p.cancel_bound hf sub hz
  refine ⟨c,fun x => ?_⟩
  by_contra hn
  have hpos : 0 < weight r := weight_pos.mpr ⟨x,sub_ne_zero.mpr hn⟩
  have := hr.minimum hpos
  omega

theorem Vanishes.projective (h : Vanishes f m) (k : Vanishes g m)
    (hf : 0 < weight f) (hs : 2 * (hits f ∪ hits g).card < 3 * 2^m) :
    ∃ c : K, ∀ x, g x = c * f x := by
  have hl : weight f ≤ (hits f ∪ hits g).card := card_le_card subset_union_left
  obtain ⟨Y,p,rfl⟩ := h.small_pivot hf (by omega)
  exact p.toPivot.projective subset_union_left subset_union_right k hs

theorem SmallPivot.constant_factor (p : SmallPivot f Y)
    (hg : Vanishes (fun x => f x * g x) Y.card) :
    ∃ c, ∀ x, f x ≠ 0 → g x = c := by
  have sub : hits (fun x => f x * g x) ⊆ hits f := by
    intro x hx
    exact mem_hits.mpr (left_ne_zero_of_mul (mem_hits.mp hx))
  obtain ⟨c,hc⟩ := p.toPivot.projective (Subset.rfl : hits f ⊆ hits f) sub hg p.small
  exact ⟨c,fun x hx => mul_left_cancel₀ hx ((hc x).trans (mul_comm c _))⟩

end Mettapedia.Combinatorics.WitnessRigidity
