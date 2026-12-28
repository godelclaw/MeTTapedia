import Mettapedia.Combinatorics.WitnessRigidity.PrivateColor

/-!
# Pairing the two orientations before counting directions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
open Finset CrossRead RereadGap
open scoped Classical

noncomputable section

variable {A : Type*} [Fintype A] {H : Finset (Finset A)} {S : Finset A}
variable {r : A → A} {p : A → Bool} {t : ℕ}

def heads (p : A → Bool) (S : Finset A) := S.filter fun i => p i = true

def paired (r : A → A) (S : Finset A) := S ∪ S.image r

omit [Fintype A] in
theorem paired_mono {T : Finset A} (r : A → A) (h : T ⊆ S) : paired r T ⊆ paired r S :=
  union_subset_union h (image_mono r h)

omit [Fintype A] in
theorem paired_count (hr : Function.Involutive r) (hp : ∀ i, p i ≠ p (r i))
    (h : ∀ i ∈ S, p i = true) : (paired r S).card = 2 * S.card := by
  have hd : Disjoint S (S.image r) := by
    refine disjoint_left.mpr fun i hi hu => ?_
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    exact hp j ((h _ hj).trans (h _ hi).symm)
  rw [paired,card_union_of_disjoint hd,card_image_of_injective _ hr.injective,two_mul]

omit [Fintype A] in
theorem paired_heads (hr : Function.Involutive r) (hp : ∀ i, p i ≠ p (r i))
    (hs : ∀ i ∈ S, r i ∈ S) : paired r (heads p S) = S := by
  ext i
  constructor
  · intro hi
    rcases mem_union.mp hi with h|h
    · exact (mem_filter.mp h).1
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact hs j (mem_filter.mp hj).1
  · intro hi
    by_cases h : p i = true
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
    have hu : p (r i) = true := by
      have := hp i
      cases hi' : p i <;> cases hj : p (r i) <;> simp_all
    exact mem_union_right _ (mem_image.mpr ⟨r i,mem_filter.mpr ⟨hs i hi,hu⟩,hr i⟩)

def pair_sets (r : A → A) (p : A → Bool) (t : ℕ) :=
  ((heads p univ).powersetCard t).image (paired r)

theorem pair_count (r : A → A) (p : A → Bool) (t : ℕ) :
    (pair_sets r p t).card ≤ (heads p univ).card.choose t :=
  card_image_le.trans_eq (card_powersetCard _ _)

theorem pair_size (hr : Function.Involutive r) (hp : ∀ i, p i ≠ p (r i))
    (h : S ∈ pair_sets r p t) : S.card = 2 * t := by
  obtain ⟨U,hu,rfl⟩ := mem_image.mp h
  obtain ⟨he,hc⟩ := mem_powersetCard.mp hu
  rw [paired_count hr hp (fun i hi => (mem_filter.mp (he hi)).2),hc]

theorem pair_subset (hr : Function.Involutive r) (hp : ∀ i, p i ≠ p (r i))
    (hs : ∀ i ∈ S, r i ∈ S) (ht : 2*t ≤ S.card) :
    ∃ U ∈ pair_sets r p t, U ⊆ S := by
  have hh : S.card = 2*(heads p S).card := by
    exact (congrArg card (paired_heads hr hp hs)).symm.trans
      (paired_count hr hp (fun _ hi => (mem_filter.mp hi).2))
  obtain ⟨T,he,hc⟩ := le_card_iff_exists_subset_card.mp (show t ≤ (heads p S).card by omega)
  have he' : T ⊆ heads p univ := he.trans (filter_subset_filter _ (subset_univ _))
  exact ⟨_,mem_image.mpr ⟨T,mem_powersetCard.mpr ⟨he',hc⟩,rfl⟩,
    by simpa only [paired_heads hr hp hs] using paired_mono r he⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
