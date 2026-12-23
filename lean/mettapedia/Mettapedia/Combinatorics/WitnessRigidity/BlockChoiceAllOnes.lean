import Mettapedia.Combinatorics.WitnessRigidity.BlockChoiceCount
import Mettapedia.Combinatorics.WitnessRigidity.BlockChoiceCheck

/-!
# What a promise forces along the all-ones history
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
open SeedChoice
variable {J B : Type*} [Fintype J] [Fintype B] [DecidableEq J] [DecidableEq B]
def covers (s : Finset (Site J B)) (l : Finset (J × B)) :=
  ∀ x : Data J B, (∀ i ∈ s, x i = true) → yes x = true → ∃ w ∈ l, ok x w

def cell (j : J) : B ↪ Site J B :=
  ⟨fun b => .inr (j,b),fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2⟩

omit [Fintype J] [Fintype B] [DecidableEq J] [DecidableEq B] in
@[simp] theorem cell_apply (j : J) (b : B) : cell j b = .inr (j,b) := rfl

def row (j : J) : Finset (Site J B) := univ.map (cell j)

omit [Fintype J] [DecidableEq J] [DecidableEq B] in
@[simp] theorem row_card (j : J) : (row (B := B) j).card = Fintype.card B := by simp [row]

omit [Fintype J] [DecidableEq J] [DecidableEq B] in
@[simp] theorem mem_row (j i : J) (b : B) : Sum.inr (i,b) ∈ row j ↔ i = j := by
  simp [row,eq_comm]

variable {s : Finset (Site J B)} {l : Finset (J × B)}

omit [Fintype J] in
theorem rows_forced (h : covers s l) :
    ∃ j, row j ⊆ s ∪ (l.image Sum.inr) := by
  let x : Data J B := Sum.elim (fun _ => true) (fun w => decide (Sum.inr w ∈ s ∨ w ∈ l))
  have hs : ∀ i ∈ s, x i = true := by
    intro i hi
    cases i <;> simp [x,hi]
  obtain ⟨w,hw,hv⟩ := h x hs ((yes_iff _).mpr (.inl rfl))
  have hl : live x w.1 := hv.resolve_right (by simp [x,hw])
  refine ⟨w.1,fun i hi => ?_⟩
  obtain ⟨b,_,rfl⟩ := mem_map.mp hi
  simpa [x] using hl b

omit [Fintype J] [DecidableEq J] [DecidableEq B] in
theorem all_named (h : covers s l) (hc : .inl () ∉ s) (hr : s.card < Fintype.card B)
    (j : J) : ∃ b, (j,b) ∈ l := by
  let y : Data J B := Sum.elim (fun _ => false)
    (fun w => decide (w.1 = j ∨ Sum.inr w ∈ s))
  have hs : ∀ i ∈ s, y i = true := by
    intro i hi
    cases i with
    | inl a => cases a; exact False.elim (hc hi)
    | inr w => simp [y,hi]
  obtain ⟨⟨a,b⟩,hw,hv⟩ := h y hs ((yes_iff _).mpr (.inr ⟨j,fun _ => by simp [y]⟩))
  by_cases ha : a = j
  · exact ⟨b,ha ▸ hw⟩
  have hh : row a ⊆ s := by
    intro i hi
    obtain ⟨b',_,rfl⟩ := mem_map.mp hi
    have hl : live y a := hv.resolve_right (by simp [y])
    simpa [y,ha] using hl b'
  exact False.elim (hr.not_ge (by simpa using card_le_card hh))

end Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
