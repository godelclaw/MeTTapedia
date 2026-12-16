import Mettapedia.Combinatorics.WitnessRigidity.Partition
import Mettapedia.Combinatorics.WitnessRigidity.Recode

/-!
# Conditioning a copy code by deleting observed labels

Observe physical coordinates T. Knowing any copy fixes its entire block.
Erase the exposed labels and subtract their contribution from the target.
This is valid even for a target with no solutions. Only the exposed bits
need to be consistent with the literal map.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J G : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq J]
  {D : CopyMap ι J} {U S V z t : Finset J} {T x : Finset ι}
  {f : Finset ι → F} {A : Finset (Finset J)}

def condition (f : Finset ι → F) (T x : Finset ι) (y : Finset ι) : F :=
  if y ∩ T = x ∩ T then f y else 0

omit [Fintype ι] in
theorem condition_ne {y : Finset ι} :
    condition f T x y ≠ 0 ↔ f y ≠ 0 ∧ y ∩ T = x ∩ T := by
  by_cases h : y ∩ T = x ∩ T <;> simp [condition,h]

omit [Fintype ι] in
theorem agree_iff {x y T : Finset ι} :
    x ∩ T = y ∩ T ↔ ∀ i ∈ T, bit F i x = bit F i y := by
  have he (z : Finset ι) (i : ι) (hi : i ∈ T) : bit F i (z ∩ T) = bit F i z := by
    simp [bit,hi]
  constructor
  · intro h i hi
    rw [← he _ i hi, h, he _ i hi]
  · intro h
    apply ext_bit (K := F)
    intro i
    by_cases hi : i ∈ T
    · rw [he _ _ hi,he _ _ hi,h i hi]
    · simp [bit,hi]

theorem CopyMap.agree (D : CopyMap ι J) (z t : Finset J) (T : Finset ι) :
    D.out z ∩ T = D.out t ∩ T ↔ z ∩ T.image D.label = t ∩ T.image D.label := by
  rw [agree_iff,agree_iff]
  constructor
  · intro h j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have e := congrArg (flip (D.inverted i)) (h i hi)
    simpa only [D.read,flip_twice] using e
  · intro h i hi
    rw [D.read,D.read,h _ (mem_image_of_mem _ hi)]

theorem CopyMap.restore (D : CopyMap ι J) (hd : Disjoint z t) :
    (D.reorient t (fun _ => true)).out z = D.out (z ∪ t) := by
  apply ext_bit (K := F)
  intro i
  rw [read, read]
  by_cases h : D.label i ∈ t
  · have hn := disjoint_right.mp hd h
    cases e : D.inverted i <;> simp [bit,reorient,h,hn,e,flip]
  · simp [bit,reorient,h]

section Additive
variable [AddCommGroup G] [DecidableEq G] {c : J → G} {a : G}

omit [DecidableEq J] in
theorem mem_fibre : z ∈ fibre U c a ↔ z ⊆ U ∧ (∑ j ∈ z, c j) = a := by
  simp [fibre]

/-- With t the exposed ones, the remaining target is a minus their sum. -/
theorem fibre_erase (ht : t ⊆ U ∩ V) :
    z ∈ fibre U c a ∧ z ∩ V = t ↔
      ∃ y ∈ fibre (U \ V) c (a - ∑ j ∈ t, c j), y ∪ t = z := by
  constructor
  · rintro ⟨hz,rfl⟩
    obtain ⟨hu,he⟩ := mem_fibre.mp hz
    refine ⟨z \ V, mem_fibre.mpr ⟨sdiff_subset_sdiff hu (Subset.rfl), ?_⟩, sdiff_union_inter z V⟩
    rw [eq_sub_iff_add_eq, ← sum_union (disjoint_sdiff_inter z V), sdiff_union_inter, he]
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨hu,he⟩ := mem_fibre.mp hy
    have hv : t ⊆ V := ht.trans inter_subset_right
    have hd : Disjoint y V := Disjoint.mono_left hu sdiff_disjoint
    refine ⟨mem_fibre.mpr ⟨union_subset (hu.trans sdiff_subset) (ht.trans inter_subset_left), ?_⟩, ?_⟩
    · rw [sum_union (hd.mono_right hv), he, sub_add_cancel]
    · rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp hd,
        inter_eq_left.mpr hv, empty_union]

theorem Encodes.condition_fibre (h : Encodes f D U (fibre U c a)) (ht : t ⊆ U)
    (hx : x ∩ T = D.out t ∩ T) :
    Encodes (condition f T x) (D.reorient (t ∩ T.image D.label) (fun _ => true))
      (U \ T.image D.label) (fibre (U \ T.image D.label) c
        (a - ∑ j ∈ t ∩ T.image D.label, c j)) := by
  let V := T.image D.label
  have hr {y} (hy : y ⊆ U \ V) :
      (D.reorient (t ∩ V) (fun _ => true)).out y = D.out (y ∪ t ∩ V) :=
    D.restore ((Disjoint.mono_left hy sdiff_disjoint).mono_right inter_subset_right)
  refine ⟨fun j hj => h.odd j (mem_sdiff.mp hj).1, fun _ hy => (mem_fibre.mp hy).1, ?_⟩
  intro u
  rw [condition_ne,h.eq,hx]
  constructor
  · rintro ⟨⟨z,hz,rfl⟩,hzt⟩
    obtain ⟨y,hy,rfl⟩ := (fibre_erase (inter_subset_inter ht (Subset.rfl : V ⊆ V))).mp
      ⟨hz,(D.agree _ _ _).mp hzt⟩
    exact ⟨y,hy,hr (mem_fibre.mp hy).1⟩
  · rintro ⟨y,hy,rfl⟩
    have hy' := (fibre_erase (c := c) (a := a) (inter_subset_inter ht (Subset.rfl : V ⊆ V))
      (z := y ∪ t ∩ V)).mpr ⟨y,hy,rfl⟩
    rw [hr (mem_fibre.mp hy).1]
    exact ⟨⟨_,hy'.1,rfl⟩,(D.agree _ _ _).mpr hy'.2⟩

end Additive

theorem slice_erase (U S V : Finset J) (a : F) :
    slice (U \ V) (S \ V) a = slice (U \ V) S a := by
  ext z
  rw [mem_slice,mem_slice]
  refine and_congr_right fun hz => ?_
  have he : z ∩ (S \ V) = z ∩ S := by
    ext j
    simp only [mem_inter, mem_sdiff]
    exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,(mem_sdiff.mp (hz h.1)).2⟩⟩
  rw [he]

theorem Encodes.condition_slice {a : F} (h : Encodes f D U (slice U S a)) (ht : t ⊆ U)
    (hx : x ∩ T = D.out t ∩ T) :
    Encodes (condition f T x) (D.reorient (t ∩ T.image D.label) (fun _ => true))
      (U \ T.image D.label) (slice (U \ T.image D.label) (S \ T.image D.label)
        (a - ((t ∩ T.image D.label ∩ S).card : F))) := by
  rw [slice_eq_fibre] at h
  have he := h.condition_fibre ht hx
  rw [slice_erase, slice_eq_fibre]
  rw [bit_sum, inter_comm S] at he
  exact he

theorem Encodes.inconsistent (h : Encodes f D U A)
    (hx : ∀ t ⊆ U, x ∩ T ≠ D.out t ∩ T) : condition f T x = 0 := by
  funext y
  by_contra hn
  obtain ⟨hy,he⟩ := condition_ne.mp hn
  obtain ⟨z,hz,rfl⟩ := (h.eq _).mp hy
  exact hx z (h.active _ hz) he.symm

end Mettapedia.Combinatorics.WitnessRigidity
