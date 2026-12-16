import Mettapedia.Combinatorics.WitnessRigidity.Thin

/-!
# Extending partial assignments through a ternary equation

Two unfixed checked coordinates can supply any missing residue. In
particular, when the check uses at least four labels, every pair of
labels is unrestricted. Copies are then visible from two-coordinate
projections of the physical support alone.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq J]
  {D : CopyMap ι J} {U T R z : Finset J} {a : F} {f : Finset ι → F}
  {i j : J} {d m : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem slice_extends (ht : T ⊆ U) (hr : R ⊆ U) (hz : z ⊆ R)
    (hs : 2 ≤ (T \ R).card) (a : F) : ∃ y ∈ slice U T a, y ∩ R = z := by
  obtain ⟨k,le,hk⟩ : ∃ k : ℕ, k ≤ 2 ∧ (k:F) = a - ((z ∩ T).card : F) := by
    have h : ∀ b : F, ∃ k : ℕ, k ≤ 2 ∧ (k:F) = b := by
      intro b
      rcases (show ∀ x : F, x = 0 ∨ x = 1 ∨ x = 2 by decide) b with rfl|rfl|rfl
      · exact ⟨0,by decide,by decide⟩
      · exact ⟨1,by decide,by decide⟩
      · exact ⟨2,by decide,by decide⟩
    exact h _
  obtain ⟨w,hw,he⟩ := exists_subset_card_eq (le.trans hs)
  have wt : w ⊆ T := hw.trans sdiff_subset
  have wr : Disjoint w R := disjoint_left.mpr fun _ h => (mem_sdiff.mp (hw h)).2
  refine ⟨w ∪ z,mem_slice.mpr ⟨union_subset (wt.trans ht) (hz.trans hr),?_⟩,?_⟩
  · rw [union_inter_distrib_right,inter_eq_left.mpr wt,
      card_union_of_disjoint (wr.mono_right (inter_subset_left.trans hz)),he,Nat.cast_add,hk]
    ring
  · rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp wr,empty_union,inter_eq_left.mpr hz]

omit [Fintype ι] [DecidableEq ι] in
theorem slice_two (ht : T ⊆ U) (hT : 4 ≤ T.card) (hi : i ∈ U) (hj : j ∈ U)
    (z : Finset J) (a : F) :
    ∃ y ∈ slice U T a, bit F i y = bit F i z ∧ bit F j y = bit F j z := by
  let R : Finset J := {i,j}
  have hr : R ⊆ U := insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
  have hs : 2 ≤ (T \ R).card := by
    rw [card_sdiff]
    have h : R.card ≤ 2 := (card_insert_le ..).trans (by simp)
    have h' : (R ∩ T).card ≤ R.card := card_le_card inter_subset_left
    omega
  obtain ⟨y,hy,he⟩ := slice_extends ht hr (inter_subset_right (s₁ := z)) hs a
  refine ⟨y,hy,?_,?_⟩
  · simpa [R,bit] using congrArg (bit F i) he
  · simpa [R,bit] using congrArg (bit F j) he

theorem Encodes.column_eq (h : Encodes f D U (slice U T a)) (ht : T ⊆ U)
    (hT : 4 ≤ T.card) {u v : ι} (hu : D.label u ∈ U) :
    (∃ b : Bool, ∀ x, f x ≠ 0 → bit F u x = flip b (bit F v x)) ↔ D.label u = D.label v := by
  constructor
  · rintro ⟨b,hb⟩
    have read (z : Finset J) :
        ∃ y ∈ slice U T a, bit F (D.label u) y = bit F (D.label u) z ∧
          bit F (D.label v) y = bit F (D.label v) (z ∩ U) := by
      by_cases hv : D.label v ∈ U
      · obtain ⟨y,hy,h₁,h₂⟩ := slice_two ht hT hu hv z a
        exact ⟨y,hy,h₁,by simpa [bit,hv] using h₂⟩
      · obtain ⟨y,hy,h₁,_⟩ := slice_two ht hT hu hu z a
        exact ⟨y,hy,h₁,by simp [bit,hv,notMem_mono (h.active _ hy) hv]⟩
    have eq (z : Finset J) : flip (D.inverted u) (bit F (D.label u) z) =
        flip b (flip (D.inverted v) (bit F (D.label v) (z ∩ U))) := by
      obtain ⟨y,hy,h₁,h₂⟩ := read z
      have := hb _ ((h.eq _).mpr ⟨_,hy,rfl⟩)
      rwa [D.read,D.read,h₁,h₂] at this
    by_contra hn
    have e₀ := eq ∅
    have e₁ := eq {D.label u}
    simp [bit,Ne.symm hn] at e₀ e₁
    have he := e₀.trans e₁.symm
    exact zero_ne_one (by simpa using congrArg (flip (D.inverted u)) he : (0:F) = 1)
  · intro e
    refine ⟨xor (D.inverted u) (D.inverted v),fun x hx => ?_⟩
    obtain ⟨y,_,rfl⟩ := (h.eq _).mp hx
    rw [D.read,D.read,e]
    exact (show ∀ b c : Bool, ∀ z : F, flip b z = flip (xor b c) (flip c z) by decide) _ _ _

end Mettapedia.Combinatorics.WitnessRigidity
