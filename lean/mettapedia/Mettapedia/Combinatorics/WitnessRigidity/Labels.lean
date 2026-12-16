import Mettapedia.Combinatorics.WitnessRigidity.Recode

/-!
# Turning a layout into a single equation on labels

Label the observed coordinates and give the two auxiliary bits fresh
labels. The affine equation on these labels becomes a cardinality
slice after orienting its nonzero coefficients.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Y y x z : Finset ι}
variable {f g h : Finset ι → F} {i j : ι}
variable {C : Layout ι} {u v : F}

def inputTag (j : ι) : Source ι := .inl (some j)

def labels (Y : Finset ι) : Finset (Source ι) :=
  insert (.inr false) (insert (.inr true) (Y.image inputTag))

omit [Fintype ι] [DecidableEq ι] in
theorem inputTag_inj : Function.Injective (inputTag (ι := ι)) :=
  fun _ _ he => Option.some.inj (Sum.inl.inj he)

omit [Fintype ι] in
theorem labels_card (Y : Finset ι) : (labels Y).card = Y.card + 2 := by
  unfold labels
  rw [card_insert_of_notMem,card_insert_of_notMem,card_image_of_injective _ inputTag_inj]
  · simp [inputTag]
  · simp [inputTag]

omit [Fintype ι] in
theorem mem_labels {j : ι} : inputTag j ∈ labels Y ↔ j ∈ Y := by
  simp [inputTag,labels]

def Layout.copies (C : Layout ι) : CopyMap ι (Source ι) :=
  ⟨fun i => (C i).src,fun i => (C i).invert⟩

theorem Layout.OddBlocks.oddOn (ho : C.OddBlocks Y) : C.copies.OddOn (labels Y) := by
  intro j hj
  simp only [labels,mem_insert,mem_image] at hj
  rcases hj with rfl|rfl|⟨k,hk,rfl⟩
  · exact ho.2 false
  · exact ho.2 true
  · exact ho.1 k hk

/-- Turn three arguments into one finite assignment of label bits. -/
def pack (Y y : Finset ι) (u v : F) : Finset (Source ι) :=
  (labels Y).filter fun s => sourceValue s y u v = 1

def unpack (w : Finset (Source ι)) : Finset ι :=
  univ.filter fun i => inputTag i ∈ w

theorem unpack_subset {w : Finset (Source ι)} (h : w ⊆ labels Y) : unpack w ⊆ Y :=
  fun _ hi => mem_labels.mp (h (mem_filter.mp hi).2)

omit [Fintype ι] in
theorem pack_read (hy : y ⊆ Y) (hu : u ≠ 2) (hv : v ≠ 2) (s : Source ι) :
    bit F s (pack Y y u v) = sourceValue s y u v := by
  have ok : sourceValue s y u v ≠ 2 := by
    rcases s with r|(_|_)
    · exact read_ok _ _
    · exact hu
    · exact hv
  rcases (is_bit _).mp ok with he|he
  · have hn : s ∉ pack Y y u v := fun h =>
      zero_ne_one (he.symm.trans (mem_filter.mp h).2)
    rw [bit,ite_eq_right hn,he]
  · have included : s ∈ labels Y := by
      rcases s with (_|i)|b
      · exact (zero_ne_one he).elim
      · apply mem_labels.mpr
        apply hy
        by_contra hn
        change bit F i y = 1 at he
        simp [bit,hn] at he
      · cases b <;> simp [labels]
    have hp : s ∈ pack Y y u v := mem_filter.mpr ⟨included,he⟩
    rw [bit,ite_eq_left hp,he]

theorem unpack_read {w : Finset (Source ι)} (h : w ⊆ labels Y) (s : Source ι) :
    sourceValue s (unpack w) (bit F (.inr false) w) (bit F (.inr true) w) =
      bit F s w := by
  rcases s with (_|i)|(_|_)
  · have hn : Sum.inl (α := Option ι) (β := Bool) none ∉ w := by
      intro he
      have := h he
      simp [labels,inputTag] at this
    simp [bit,hn,sourceValue,read]
  · change bit F i (unpack w) = bit F (inputTag i) w
    simp [unpack,bit]
  · rfl
  · rfl

theorem Layout.out_eq (C : Layout ι) {w : Finset (Source ι)}
    (he : ∀ s, bit F s w = sourceValue s y u v) : C.copies.out w = C.encode y u v := by
  unfold CopyMap.out Layout.encode
  exact filter_congr (fun i _ => by simp [copies,Wire.value,he])

def rowCoeff (g : Finset ι → F) : Source ι → F
  | .inl none => 0
  | .inl (some i) => slope g i
  | .inr _ => 1


omit [Fintype ι] in
theorem row_balance (hg : LinearForm g) {w : Finset (Source ι)}
    (hw : w ⊆ labels Y) (hy : y ⊆ Y)
    (hr : ∀ s, bit F s w = sourceValue s y u v) :
    (∑ s ∈ w, rowCoeff g s) = -g ∅ ↔ g y + u + v = 0 := by
  have he : (∑ s ∈ w, rowCoeff g s) =
      ∑ s ∈ labels Y, sourceValue s y u v * rowCoeff g s := by
    simp_rw [← hr,bit,ite_mul,one_mul,zero_mul]
    rw [sum_ite_mem _ _ (rowCoeff g), inter_eq_right.mpr hw]
  have ei : (Sum.inr false : Source ι) ∉ insert (.inr true) (Y.image inputTag) := by
    simp [inputTag]
  have ej : (Sum.inr true : Source ι) ∉ Y.image inputTag := by simp [inputTag]
  rw [he,labels,sum_insert ei, sum_insert ej, sum_image inputTag_inj.injOn]
  change u * 1 + (v * 1 + ∑ j ∈ Y, bit F j y * slope g j) = -g ∅ ↔ _
  have aux : (∑ j ∈ Y, bit F j y * slope g j) = ∑ j ∈ y, slope g j := by
    simp only [bit,ite_mul,one_mul,zero_mul]
    rw [sum_ite_mem _ _ (slope g),inter_eq_right.mpr hy]
  rw [aux,hg.expand y,← add_eq_zero_iff_eq_neg]
  ring_nf

theorem Layout.as_row (he : Presents f Y C g) (ho : C.OddBlocks Y) :
    Encodes f C.copies (labels Y) (row (labels Y) (rowCoeff g) (-g ∅)) := by
  refine ⟨ho.oddOn,fun _ hz => (mem_row.mp hz).1,?_⟩
  intro x
  constructor
  · intro hx
    have hm := (he.support x).mp hx
    obtain ⟨u,hu,ex⟩ := mem_image.mp hm
    have hv := mem_choices.mp hu
    have hy : x ∩ Y ⊆ Y := inter_subset_right
    have hr := pack_read hy hv.1 hv.2
    have hw : pack Y (x ∩ Y) u (-g (x ∩ Y)-u) ⊆ labels Y := filter_subset _ _
    refine ⟨_,mem_row.mpr ⟨hw,(row_balance he.linear hw hy hr).mpr (by ring)⟩,?_⟩
    exact (C.out_eq hr).trans ex
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨hw,hrow⟩ := mem_row.mp hw
    have hy := unpack_subset hw
    have hr := fun s => (unpack_read hw s).symm
    have eq := (row_balance he.linear hw hy hr).mp hrow
    let u := bit F (Sum.inr false) w
    let v := bit F (Sum.inr true) w
    have hv : -g (unpack w) - u = v := by
      change g (unpack w) + u + v = 0 at eq
      rw [sub_eq_add_neg,← neg_add,eq_neg_of_add_eq_zero_left eq,neg_neg]
    apply (he.support _).mpr
    rw [C.out_eq hr,he.valid.recover hy]
    exact mem_image.mpr ⟨u,mem_choices.mpr ⟨bit_ok _ _,by rw [hv];exact bit_ok _ _⟩,
      by rw [hv]⟩

theorem Presents.as_slice (he : Presents f Y C g) (ho : C.OddBlocks Y) :
    ∃ (D : CopyMap ι (Source ι)) (S : Finset (Source ι)) (a : F),
      S ⊆ labels Y ∧ Encodes f D (labels Y) (slice (labels Y) S a) := by
  obtain ⟨D,a,h⟩ := (Layout.as_row he ho).normalize
  exact ⟨D,_,a,filter_subset _ _,h⟩

end Mettapedia.Combinatorics.WitnessRigidity
