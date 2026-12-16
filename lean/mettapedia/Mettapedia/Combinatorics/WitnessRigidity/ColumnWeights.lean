import Mettapedia.Combinatorics.WitnessRigidity.FullCube
import Mettapedia.Combinatorics.WitnessRigidity.Partition

/-!
# Unary weights for an optional residue bit

A list of signed columns uses the same collected weights for all
possible values of the last bit. This separates the computation on
the explicit input cube from one final factor.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
  {C : ι → Output ι} {S x z : Finset ι} {A : Finset (Finset ι)}

deriving instance DecidableEq for Column

def Output.copies (C : ι → Output ι) : CopyMap ι (Column ι) :=
  ⟨fun i => (C i).column,fun i => (C i).inverted⟩

def Output.inputs (C : ι → Output ι) (w : ι → F → R) (j : ι) :=
  (Output.copies C).collect w (.input j)

def Output.offset (C : ι → Output ι) (w : ι → F → R) (v : F) :=
  (Output.copies C).collect w .pin 0 * (Output.copies C).collect w .residue v

def Uses (C : ι → Output ι) (S : Finset ι) : Prop :=
  ∀ i j, (C i).column = .input j → j ∈ S

def Column.atBit (z : Finset ι) (v : F) : Column ι → F
  | .pin => 0
  | .input j => bit F j z
  | .residue => v

def ReadBy (C : ι → Output ι) (x z : Finset ι) (v : F) : Prop :=
  ∀ i, bit F i x = flip (C i).inverted ((C i).column.atBit z v)

omit [Fintype ι] in
theorem Uses.mem (h : Uses C S) (i : ι) :
    (C i).column ∈ insert .pin (insert .residue (S.image Column.input)) := by
  cases e : (C i).column with
  | pin => simp
  | residue => simp
  | input j => exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (h i j e)))

theorem ReadBy.mass_eq {v : F} (h : ReadBy C x z v) (hs : Uses C S) (w : ι → F → R) :
    mass w x = Output.offset C w v * localMass S (Output.inputs C w) z := by
  let T := insert (Column.pin : Column ι) (insert .residue (S.image Column.input))
  let D := Output.copies C
  have hm (i : ι) (_ : i ∈ univ) : D.label i ∈ T := hs.mem i
  have eq : mass w x = ∏ j ∈ T, D.collect w j (j.atBit z v) := by
    rw [mass,← prod_fiberwise_of_maps_to hm]
    apply prod_congr rfl
    intro j _
    apply prod_congr rfl
    intro i hi
    have e : (C i).column = j := (mem_filter.mp hi).2
    rw [h,e]
    rfl
  have hinj : Function.Injective (Column.input (ι := ι)) := fun i j he => by cases he; rfl
  rw [eq]
  unfold T
  rw [prod_insert,prod_insert,prod_image hinj.injOn,← mul_assoc]
  · rfl
  · simp
  · simp

omit [Fintype ι] in
theorem CopyBasis.read (h : CopyBasis A S) :
    ∃ C, Uses C S ∧ ∀ x ∈ A, ReadBy C x (x ∩ S) 0 := by
  have eq (i : ι) : ∃ c : Output ι, (∀ j, c.column = .input j → j ∈ S) ∧
      ∀ x ∈ A, bit F i x = flip c.inverted (c.column.atBit (x ∩ S) 0) := by
    obtain ⟨b,e|⟨j,hj,e⟩⟩ := h i
    · exact ⟨⟨.pin,b⟩,by simp,e⟩
    · refine ⟨⟨.input j,b⟩,?_,fun x hx => ?_⟩
      · intro k he; cases he; exact hj
      · simpa [Column.atBit,bit,hj] using e x hx
  choose C hc he using eq
  exact ⟨C,hc,fun x hx i => he i x hx⟩

theorem CopyBasis.partition_eq (h : CopyBasis A S) :
    ∃ C, Uses C S ∧ ∀ w : ι → F → R, partition A w =
      Output.offset C w 0 * ∑ z ∈ projection A S, localMass S (Output.inputs C w) z := by
  obtain ⟨C,hc,he⟩ := h.read
  refine ⟨C,hc,fun w => ?_⟩
  rw [partition,projection,sum_image h.injective,mul_sum]
  exact sum_congr rfl fun x hx => (he x hx).mass_eq hc w

theorem CopyBasis.product (h : CopyBasis A S) (hw : A.card = 2^S.card) :
    ∃ C, Uses C S ∧ ∀ w : ι → F → R, partition A w =
      Output.offset C w 0 * ∏ j ∈ S, (Output.inputs C w j 1 + Output.inputs C w j 0) := by
  have hp : projection A S = S.powerset := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      exact mem_powerset.mpr inter_subset_right
    · rw [card_powerset,h.card,hw]
  obtain ⟨C,hc,he⟩ := h.partition_eq (R := R)
  exact ⟨C,hc,fun w => by rw [he w,hp,localMass_total]⟩

variable {K : Type*} [Field K] [DecidableEq K] {L : Layer ι}

def residueBit (s : K) : F := if s-1 = 1 then 1 else 0

omit [Fintype ι] [DecidableEq K] [DecidableEq ι] in
theorem Wiring.uses (w : Wiring K S C) : Uses C S := by
  intro i j e
  have h := w.valid i
  rw [e] at h
  exact h

omit [Fintype ι] in
theorem Output.as_bit {c : Output ι} (h : c.column.valid K S) (hz : L.score K z ≠ 0) :
    (if c.value L K z = 1 then (1:F) else 0) =
      flip c.inverted (c.column.atBit z (residueBit (L.score K z))) := by
  rcases c with ⟨e,b⟩
  cases e with
  | pin => cases b <;> simp [Output.value,Column.value,flip,Column.atBit]
  | input j =>
    by_cases hj : j ∈ z <;> cases b <;>
      simp [Output.value,Column.value,flip,Column.atBit,WitnessRigidity.bit,hj]
  | residue =>
    change (3:K) = 0 at h
    have e : L.score K z - 1 = 0 ∨ L.score K z - 1 = 1 := by
      rcases (L.ternary h z).resolve_left hz with e|e
      · exact .inl (sub_eq_zero.mpr e)
      · exact .inr (by linear_combination e - h)
    rcases e with e|e <;> cases b <;>
      simp [Output.value,Column.value,flip,Column.atBit,residueBit,e]

theorem Wiring.readBy (w : Wiring K S C) (hz : L.score K z ≠ 0) :
    ReadBy C (L.out K C z) z (residueBit (L.score K z)) := by
  intro i
  simpa [WitnessRigidity.bit,Layer.out] using Output.as_bit (w.valid i) hz

end Mettapedia.Combinatorics.WitnessRigidity
