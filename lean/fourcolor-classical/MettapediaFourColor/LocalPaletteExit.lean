import MettapediaFourColor.LocalPaletteComponent
import MettapediaFourColor.LocalPaletteDisk

/-! # Three overlapping Kempe switches use the four phases -/
namespace FourColor.Augment.Local.Palette.Disk

def openMap (p : V → Dye) : Prop :=
  ∀ i j : V, (g i).testBit j.val = true → i ≠ 28 → j ≠ 28 → p i ≠ p j

/-- A single defect with equal colours at its two opposite tips. -/
def gap (i : V) := if i = 28 then (2 : Dye) else old i

theorem single :
    (g 28).testBit 29 = true ∧
    (∀ i j : V, (g i).testBit j.val = true → gap i = gap j →
      i = 28 ∧ j = 29 ∨ i = 29 ∧ j = 28) ∧
    (∀ i : V, (g 28).testBit i.val = true → (g 29).testBit i.val = true → gap i = 0) := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

/-- In particular, take the palette to be the Klein group. Allow
independent encodings of the old and new colours. -/
theorem every_shift {Γ : Type} [AddGroup Γ] (r s : Dye ≃ Γ)
    {u : V → Dye} (a : Valid g u) (d : Γ) :
    ∃ i, i ≠ 28 ∧ s (u i) - r (gap i) = d := by
  obtain ⟨i,e,h⟩ := meets a ((r.trans (Equiv.addLeft d)).trans s.symm)
  refine ⟨i,e,sub_eq_iff_eq_add.mpr ?_⟩
  rw [h,gap,ite_eq_right e]
  exact s.apply_symm_apply _

def first : List V := [23,1,6,24,25,16,4,16,25,15,8,26,27]
def second : List V := [11,21,29,26,18,10,0,1,14,15]
def third : List V := [3,2,30,12,5,1,7,10,19]
def p := flip old 0 1 first
def q := flip p 0 2 second
def f := flip q 2 3 third
def finish (i : V) := if i = 28 then 3 else f i

local instance (g : Net 31) (i j : V) : Decidable (arc g i j) := by unfold arc; infer_instance

local instance (g : Net 31) : DecidableRel (arc g) :=
  fun i j => by unfold arc; infer_instance

private theorem start : openMap old := by unfold openMap; decide +kernel

theorem legal : openMap p ∧ openMap q ∧ openMap f ∧ Valid g finish := by
  unfold openMap Valid
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem switches :
    Switch g 28 old p 0 1 23 ∧ Switch g 28 p q 0 2 11 ∧ Switch g 28 q f 2 3 3 := by
  have a : Spans g 28 old 0 1 first := by
    unfold Spans link allowed arc
    refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
  have b : Spans g 28 p 0 2 second := by
    unfold Spans link allowed arc
    refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
  have c : Spans g 28 q 2 3 third := by
    unfold Spans link allowed arc
    refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
  exact ⟨a.step,b.step,c.step⟩

theorem story :
    openMap old ∧ Switch g 28 old p 0 1 23 ∧ openMap p ∧
    Switch g 28 p q 0 2 11 ∧ openMap q ∧ Switch g 28 q f 2 3 3 ∧ openMap f ∧
    (∀ i, i ≠ 28 → finish i = f i) ∧ Valid g finish ∧
    (∀ u, Valid g u → ∀ r : Equiv.Perm Dye, ∃ i, i ≠ 28 ∧ u i = r (old i)) := by
  obtain ⟨a,b,c⟩ := switches
  obtain ⟨d,e,l,h⟩ := legal
  exact ⟨start,a,d,b,e,c,l,fun i t => ite_eq_right t,h,fun _ v => meets v⟩

end FourColor.Augment.Local.Palette.Disk
