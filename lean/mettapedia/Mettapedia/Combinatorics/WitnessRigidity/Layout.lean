import Mettapedia.Combinatorics.WitnessRigidity.Affine

/-!
# Copy blocks and a ternary equation

A layout associates each coordinate with a constant, an observed bit,
or one of two auxiliary bits. Each occurrence may be complemented.
The auxiliary bits u, v obey a single rule z + u + v = 0 modulo three,
where z is an affine function of the observations. Once u is chosen,
v is determined.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι : Type*} [DecidableEq ι] {Y y x : Finset ι} {u v z : F}

abbrev Source (ι : Type*) := Option ι ⊕ Bool

/-- Left sources are literals (including the constant zero).
Right sources are the first and second auxiliary bit respectively. -/
def sourceValue (s : Source ι) (y : Finset ι) (u v : F) : F :=
  match s with
  | .inl r => read r y
  | .inr false => u
  | .inr true => v

structure Wire (ι : Type*) where
  src : Source ι
  invert : Bool

abbrev Layout (ι : Type*) := ι → Wire ι

def Wire.value (w : Wire ι) (y : Finset ι) (u v : F) : F :=
  flip w.invert (sourceValue w.src y u v)

/-- All observed coordinates are present and read directly. -/
structure Layout.Valid (C : Layout ι) (Y : Finset ι) : Prop where
  direct : ∀ i ∈ Y, C i = ⟨.inl (some i),false⟩
  inputs : ∀ i j, (C i).src = .inl (some j) → j ∈ Y

def Layout.block [Fintype ι] (C : Layout ι) (r : Source ι) : Finset ι :=
  univ.filter fun i => (C i).src = r

def choices (z : F) : Finset F := univ.filter fun u => u ≠ 2 ∧ -z-u ≠ 2

theorem mem_choices : u ∈ choices z ↔ u ≠ 2 ∧ -z-u ≠ 2 := by simp [choices]

theorem choices_bit (hz : z ≠ 2) : choices z = {z} := by revert z; decide

theorem choices_two : choices 2 = {0,1} := by decide

theorem other_eq (hz : z ≠ 2) : -z-z = z := by revert z; decide

theorem choices_card (z : F) : (choices z).card = 1 + miss z := by revert z; decide

theorem flip_bit (b : Bool) (hu : u ≠ 2) : flip b u ≠ 2 := by revert b u; decide

theorem bit_ok (j : ι) (y : Finset ι) : bit F j y ≠ 2 :=
  (is_bit _).mpr (bit_eq_zero_or_one F j y)

theorem read_ok (r : Option ι) (y : Finset ι) : read r y ≠ 2 := by
  cases r
  · exact (by decide : (0 : F) ≠ 2)
  · exact bit_ok _ _

theorem Wire.value_bit (w : Wire ι) (y : Finset ι) (hu : u ≠ 2) (hv : v ≠ 2) :
    w.value y u v ≠ 2 := by
  apply flip_bit
  rcases w with ⟨r|(_|_),b⟩
  · exact read_ok r y
  · exact hu
  · exact hv

variable [Fintype ι] {C : Layout ι} {g f : Finset ι → F}

/-- Realize a whole string, including copies and complemented occurrences. -/
def Layout.encode (C : Layout ι) (y : Finset ι) (u v : F) : Finset ι :=
  univ.filter fun i => (C i).value y u v = 1

theorem Layout.bit_encode (C : Layout ι) (y : Finset ι) (hu : u ≠ 2) (hv : v ≠ 2) (i : ι) :
    bit F i (C.encode y u v) = (C i).value y u v := by
  rcases (is_bit _).mp ((C i).value_bit y hu hv) with he|he <;> simp [encode,bit,he]

theorem Layout.eq_encode (hu : u ≠ 2) (hv : v ≠ 2)
    (h : ∀ i, bit F i x = (C i).value y u v) : x = C.encode y u v := by
  exact ext_bit (K := F) (fun i => (h i).trans (C.bit_encode y hu hv i).symm)

theorem Layout.Valid.recover (h : C.Valid Y) (hy : y ⊆ Y) (u v : F) :
    C.encode y u v ∩ Y = y := by
  ext i
  by_cases hi : i ∈ Y
  · rw [mem_inter, Layout.encode, mem_filter, h.direct i hi]
    simp [hi, Wire.value, sourceValue, read, flip, bit]
  · have hn := notMem_mono hy hi
    simp [hi,hn]

/-- At fixed observations, enumerate at most two distinct outputs. -/
def Layout.fibre (C : Layout ι) (y : Finset ι) (z : F) : Finset (Finset ι) :=
  (choices z).image (fun u => C.encode y u (-z-u))

theorem Layout.fibre_bit (C : Layout ι) (y : Finset ι) (hz : z ≠ 2) :
    C.fibre y z = {C.encode y z z} := by
  simp [fibre, choices_bit hz, other_eq hz]

theorem Layout.fibre_two (C : Layout ι) (y : Finset ι) :
    C.fibre y 2 = {C.encode y 0 1, C.encode y 1 0} := by
  simp [fibre, choices_two, show -(2:F) = 1 by decide]

/-- The semantics of a presentation. There is no degree or size assumption. -/
structure Presents (f : Finset ι → F) (Y : Finset ι) (C : Layout ι)
    (g : Finset ι → F) : Prop where
  valid : C.Valid Y
  linear : LinearForm g
  cells : ∀ y ⊆ Y, cell f Y y = C.fibre y (g y)

theorem Presents.support (h : Presents f Y C g) (x : Finset ι) :
    f x ≠ 0 ↔ x ∈ C.fibre (x ∩ Y) (g (x ∩ Y)) := by
  rw [← h.cells _ inter_subset_right, mem_cell, and_iff_left rfl]

end Mettapedia.Combinatorics.WitnessRigidity
