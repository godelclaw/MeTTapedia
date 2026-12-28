import Mettapedia.Combinatorics.WitnessRigidity.CrossReadReader

/-!
# Bit projections and their exact costs on a history
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProbeProjection
open Finset CrossRead
open scoped Classical

noncomputable section

variable {I J K : Type*}

/-- A physical address is fixed, or refers to a source bit with optional negation. -/
structure Wiring (I J : Type*) where
  tap : J → Option I
  mask : J → Bool

namespace Wiring

variable (p : Wiring I J) (q : Wiring J K)

def bit (p : Wiring I J) (x : Bits I) (j : J) : Bool :=
  match p.tap j with
  | none => p.mask j
  | some i => x i ^^ p.mask j

def comp (p : Wiring I J) (q : Wiring J K) : Wiring I K where
  tap k := (q.tap k).bind p.tap
  mask k := q.bit p.mask k

def trace (p : Wiring I J) (h : List J) := h.filterMap p.tap

theorem bit_comp (x : Bits I) : (p.comp q).bit x = q.bit (p.bit x) := by
  funext k
  cases h : q.tap k with
  | none => simp [comp, bit, h]
  | some j =>
    cases h' : p.tap j with
    | none => simp [comp, bit, h, h']
    | some i => simp [comp, bit, h, h']

theorem trace_comp (h : List K) : (p.comp q).trace h = p.trace (q.trace h) := by
  exact List.filterMap_filterMap.symm

def active (p : Wiring I J) (u : Finset J) := u.filter fun j => p.tap j ≠ none

/-- Distinct active addresses which disappear on identifying copies. -/
def duplicates (p : Wiring I J) (u : Finset J) :=
  (p.active u).card - ((p.active u).image p.tap).card

def silent (p : Wiring I J) (h : List J) := h.filter fun j => (p.tap j).isNone

def repeats (h : List I) := h.length - h.toFinset.card

theorem active_mono {u v : Finset J} (h : u ⊆ v) : p.active u ⊆ p.active v :=
  filter_subset_filter _ h

theorem duplicates_mono {u v : Finset J} (h : u ⊆ v) :
    p.duplicates u ≤ p.duplicates v := by
  have ha := p.active_mono h
  have hs : (p.active v).image p.tap ⊆
      (p.active u).image p.tap ∪ (p.active v \ p.active u).image p.tap := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    by_cases hj' : j ∈ p.active u
    · exact mem_union_left _ (mem_image_of_mem _ hj')
    · exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hj,hj'⟩))
  have hc := (card_le_card hs).trans (card_union_le _ _)
  have he := card_image_le (f := p.tap) (s := p.active v \ p.active u)
  rw [card_sdiff_of_subset ha] at he
  have hl := card_le_card ha
  unfold duplicates
  omega

theorem trace_support (h : List J) :
    (p.trace h).toFinset.image some = (p.active h.toFinset).image p.tap := by
  ext i
  cases i with
  | none =>
    simp [active]
  | some i =>
    simp [active, trace, List.mem_filterMap]
    grind

theorem split_length (h : List J) :
    (p.trace h).length + (p.silent h).length = h.length := by
  induction h with
  | nil => rfl
  | cons j h ih =>
    cases he : p.tap j <;> simp [trace, silent, he] at ih ⊢ <;> omega

theorem split_support (h : List J) :
    (p.active h.toFinset).card + (p.silent h).toFinset.card = h.toFinset.card := by
  have hs : (p.silent h).toFinset = h.toFinset.filter fun j => ¬ p.tap j ≠ none := by
    ext j
    simp [silent]
  rw [hs, active, card_filter_add_card_filter_not]

theorem count (h : List J) :
    (p.trace h).toFinset.card + p.duplicates h.toFinset = (p.active h.toFinset).card := by
  have hr := congrArg Finset.card (p.trace_support h)
  rw [card_image_of_injective _ (Option.some_injective _)] at hr
  rw [hr, duplicates, Nat.add_sub_of_le card_image_le]

/-- Pulling a computation back along a projection replaces the repeated fixed
probes by one new repetition per extra active address of the same source. -/
theorem conservation (h : List J) :
    repeats (p.trace h) + repeats (p.silent h) =
      repeats h + p.duplicates h.toFinset := by
  have h₁ := p.split_support h
  have h₂ := p.split_length h
  have h₃ := p.count h
  have h₄ := List.toFinset_card_le (p.trace h)
  have h₅ := List.toFinset_card_le (p.silent h)
  have h₆ := List.toFinset_card_le h
  unfold repeats
  omega

end Wiring

end

end Mettapedia.Combinatorics.WitnessRigidity.ProbeProjection
