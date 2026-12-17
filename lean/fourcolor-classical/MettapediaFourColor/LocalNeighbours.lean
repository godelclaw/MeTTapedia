import MettapediaFourColor.LocalBarrel

/-!
# The three neighbours of a triangle centre

On an inner ring the two consecutive sites have their wires on
opposite sides. This is the alternation used in the small cut bound.
-/
namespace FourColor.Augment.Local.Barrel
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {k : ℕ} {x y : V k}

def forth (x : V k) := site k (ht x) (if pos x + 1 < len k (ht x) then pos x + 1 else 0)
def back (x : V k) := site k (ht x) (if pos x = 0 then len k (ht x)-1 else pos x-1)
def mate (x : V k) := (((rings k).wire x).exists).choose

theorem mate_spec (x : V k) : wire x (mate x) :=
  wire_iff.mp (((rings k).wire x).exists).choose_spec

theorem mate_eq (w : wire x y) : mate x = y :=
  ((rings k).wire x).unique (wire_iff.mpr (mate_spec x)) (wire_iff.mpr w)

@[simp] theorem mate_mate (x : V k) : mate (mate x) = x := mate_eq (mate_spec x).symm

theorem mate_diff (x : V k) : ht x ≠ ht (mate x) := (wire_step (mate_spec x)).1

theorem forward (x : V k) :
    ht (forth x) = ht x ∧ follows (len k (ht x)) (pos x) (pos (forth x)) := by
  have a := (len_ok k (ht x)).1
  have b := slot x
  unfold forth
  split <;> rename_i h
  · have d := at_site (range x) h
    exact ⟨d.1,.inl d.2⟩
  have d := at_site (range x) a
  exact ⟨d.1,.inr ⟨by omega,d.2⟩⟩

theorem backward (x : V k) :
    ht (back x) = ht x ∧ follows (len k (ht x)) (pos (back x)) (pos x) := by
  have a := (len_ok k (ht x)).1
  have b := slot x
  unfold back
  split <;> rename_i h
  · have d := at_site (range x) (j := len k (ht x)-1) (by omega)
    exact ⟨d.1,.inr ⟨by rw [d.2]; omega,h⟩⟩
  have d := at_site (range x) (j := pos x-1) (by omega)
  exact ⟨d.1,.inl (by rw [d.2]; omega)⟩

@[simp] theorem ht_forth (x : V k) : ht (forth x) = ht x := (forward x).1
@[simp] theorem ht_back (x : V k) : ht (back x) = ht x := (backward x).1

theorem same (h : ht x = ht y) (p : pos x = pos y) : x = y :=
  (lookup x).symm.trans (by rw [h,p,lookup])

theorem forth_eq (h : ht x = ht y) (p : follows (len k (ht x)) (pos x) (pos y)) :
    forth x = y := by
  obtain ⟨a,b⟩ := forward x
  apply same (a.trans h)
  have t := slot y
  have u := slot (forth x)
  rw [← h] at t
  rw [a] at u
  unfold follows at p b
  omega

theorem back_eq (h : ht x = ht y) (p : follows (len k (ht x)) (pos y) (pos x)) :
    back x = y := by
  obtain ⟨a,b⟩ := backward x
  apply same (a.trans h)
  unfold follows at p b
  omega

@[simp] theorem forth_back (x : V k) : forth (back x) = x :=
  forth_eq (ht_back _) (by rw [ht_back]; exact (backward x).2)

@[simp] theorem back_forth (x : V k) : back (forth x) = x :=
  back_eq (ht_forth _) (by rw [ht_forth]; exact (forward x).2)

theorem separate (x : V k) : forth x ≠ back x := by
  have a := (forward x).2
  have b := (backward x).2
  have c : 6 ≤ len k (ht x) := by unfold len; split <;> decide
  intro e
  rw [e] at a
  unfold follows at a b
  omega

theorem mate_adj (x : V k) : (graph k).Adj x (mate x) := .inl (mate_spec x)
theorem forth_adj (x : V k) : (graph k).Adj x (forth x) :=
  .inr ⟨(ht_forth x).symm,.inl (forward x).2⟩
theorem back_adj (x : V k) : (graph k).Adj x (back x) :=
  .inr ⟨(ht_back x).symm,.inr (backward x).2⟩

theorem neighbours : (graph k).Adj x y ↔ y = mate x ∨ y = forth x ∨ y = back x := by
  constructor
  · rintro (w|⟨h,p|p⟩)
    · exact .inl (mate_eq w).symm
    · exact .inr (.inl (forth_eq h p).symm)
    exact .inr (.inr (back_eq h p).symm)
  rintro (rfl|rfl|rfl)
  · exact mate_adj _
  · exact forth_adj _
  exact back_adj _

theorem cubic (x : V k) : (graph k).degree x = 3 := by
  classical
  have e : (graph k).neighborFinset x = {mate x,forth x,back x} := by
    ext y
    simp [neighbours]
  have a : mate x ≠ forth x := fun t => mate_diff x (by rw [t,ht_forth])
  have b : mate x ≠ back x := fun t => mate_diff x (by rw [t,ht_back])
  rw [← card_neighborFinset_eq_degree,e]
  simp [a,b,separate]

theorem alternating (d : ¬ cap k (ht x)) :
    ht (mate (forth x)) ≠ ht (mate x) := by
  have a := (forward x).2
  simp only [pos,ht_forth,len,d,ite_false,follows] at a
  have b := ht_forth x
  have c := mate_spec x
  have e := mate_spec (forth x)
  unfold wire at c e
  unfold ht at b ⊢
  omega

end
end FourColor.Augment.Local.Barrel
