import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionLock

/-!
# A cyclic grid trade with no additional rows on seventy-one objects
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies
abbrev Site := Fin 71
abbrev Block := Finset Site
abbrev Batch := Finset Block
variable {i j x y z : Site} {T : Block} {b : Bool} {c : Site → Bool}


def starter (b : Bool) : Batch :=
  let r : Site := if b then 30 else 0
  let s : Site := if b then 0 else 30
  {{r,70,1,60},{r,7,16,65},{r,51,54,26},{s,70,7,51},{s,1,16,54},{s,60,65,26}}

theorem six (b : Bool) : (starter b).card = 6 := by cases b <;> decide +kernel

theorem quads (b : Bool) : ∀ T ∈ starter b, T.card = 4 := by
  intro T ht
  cases b <;> simp only [starter,mem_insert,mem_singleton] at ht <;>
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem keep (b : Bool) : ∀ T ∈ starter false, ∀ x ∈ T, ∀ y ∈ T,
    ∃ U ∈ starter b, x ∈ U ∧ y ∈ U := by
  intro T ht
  simp only [starter,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

set_option maxHeartbeats 800000 in
theorem offsets : ∀ z : Site, z ≠ 0 → ∃ T ∈ starter false, ∃ x ∈ T, x+z ∈ T := by
  decide +kernel

def move (i : Site) (T : Block) := T.image fun x => i+x

theorem in_move : j ∈ move i T ↔ j-i ∈ T := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rwa [add_sub_cancel_left]
  intro h
  exact mem_image.mpr ⟨_,h,add_sub_cancel ..⟩

theorem move_inj (i : Site) : Function.Injective (move i) := by
  intro T U h
  ext x
  have he : i+x ∈ move i T ↔ i+x ∈ move i U := by rw [h]
  simpa only [in_move,add_sub_cancel_left] using he

theorem moves (x y : Site) (T : Block) : move x (move y T) = move (x+y) T := by
  ext z
  rw [in_move,in_move,in_move,sub_sub]

def combine (H : Site → Batch) : Batch :=
  univ.biUnion fun i => (H i).image (move i)

theorem in_combine (H : Site → Batch) :
    T ∈ combine H ↔ ∃ i U, U ∈ H i ∧ move i U = T := by
  simp [combine]

theorem combine_le (H : Site → Batch) : (combine H).card ≤ ∑ i, (H i).card := by
  refine card_biUnion_le.trans ?_
  simp only [card_image_of_injective _ (move_inj _),le_refl]

theorem realize (H : Site → Batch) : ∃ V : Batch,
    (∀ T, T ∈ V ↔ ∃ i U, U ∈ H i ∧ move i U = T) ∧ V.card ≤ ∑ i, (H i).card :=
  ⟨combine H, fun _ => in_combine H,combine_le H⟩

def switched (c : Site → Bool) : Batch := (realize fun i => starter (c i)).choose

theorem switched_iff : T ∈ switched c ↔ ∃ i U, U ∈ starter (c i) ∧ move i U = T := by
  exact (realize fun i => starter (c i)).choose_spec.1 T

theorem member (c : Site → Bool) (i : Site) (ht : T ∈ starter (c i)) :
    move i T ∈ switched c :=
  switched_iff.mpr ⟨i,T,ht,rfl⟩

theorem covers (c : Site → Bool) : CoverTwo (switched c) := by
    intro i j h
    obtain ⟨T,ht,x,hx,hy⟩ := offsets (j-i) (mt sub_eq_zero.mp h.symm)
    obtain ⟨U,hu,h₁,h₂⟩ := keep (c (i-x)) T ht x hx _ hy
    refine ⟨move (i-x) U,member c (i-x) hu,in_move.mpr ?_,in_move.mpr ?_⟩
    · rwa [sub_sub_cancel]
    rwa [show j-(i-x) = x+(j-i) by abel]

theorem full_rows (c : Site → Bool) : ∀ T ∈ switched c, T.card = 4 := by
    intro T ht
    obtain ⟨i,U,hu,rfl⟩ := switched_iff.mp ht
    rw [move,card_image_of_injective _ (add_right_injective i),quads _ _ hu]

theorem uniform_le (H : Site → Batch) (h : ∀ i, (H i).card = 6) :
    (realize H).choose.card ≤ 71*6 := by
  refine (realize H).choose_spec.2.trans ?_
  simp only [h,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,le_refl]

theorem at_most (c : Site → Bool) : (switched c).card ≤ 71*6 :=
  uniform_le (fun i => starter (c i)) fun i => six (c i)

theorem optimal (c : Site → Bool) : Tight (switched c) 24 := by
  refine ⟨covers c,full_rows c,by simp,?_⟩
  rw [Fintype.card_fin]
  exact Nat.mul_le_mul_left 4 (at_most c)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
