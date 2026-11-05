import MettapediaFourColor.PermutationCycleJoin

/-!
# Moving one dart between two vertex cycles

Detaching a point splices its predecessor directly to its successor and
leaves the detached point fixed. Joining that singleton to another cycle
moves exactly one incidence. The surviving points of every original cycle
remain connected. This is the permutation operation behind a diagonal flip.
-/

namespace FourColor.PermutationCycleTransfer

open Equiv Equiv.Perm

variable {D : Type*} [Fintype D] [DecidableEq D]

def detach (p : Perm D) (a : D) : Perm D := p * swap a (p.symm a)

def project (p : Perm D) (a x : D) : D := if x = a then p a else x

theorem detach_apply (p : Perm D) (a x : D) :
    detach p a x = if x = a then a else if p x = a then p a else p x := by
  by_cases ha : x = a
  · subst x
    simp [detach]
  · by_cases hp : p x = a
    · have he : x = p.symm a := (p.eq_symm_apply).mpr hp
      rw [he]
      simp only [detach, Perm.mul_apply, swap_apply_right]
      simp only [← he, ha, hp, ite_false, ite_true]
    · have he : x ≠ p.symm a := fun h => hp ((p.eq_symm_apply).mp h)
      simp [detach, Perm.mul_apply, swap_apply_of_ne_of_ne ha he, ha, hp]

@[simp] theorem detach_fixed (p : Perm D) (a : D) : detach p a a = a := by
  simp [detach_apply]

theorem detach_project_step (p : Perm D) (a x : D) (moving : p a ≠ a) :
    (detach p a).SameCycle (project p a x) (project p a (p x)) := by
  by_cases ha : x = a
  · subst x
    simp only [project, ite_true, moving, ite_false]
    exact .rfl
  · have step : (detach p a).SameCycle x (detach p a x) := ⟨1, by simp⟩
    simpa only [project, ha, ite_false, detach_apply] using step

theorem detach_lifts (p : Perm D) (a : D) (moving : p a ≠ a)
    {x y : D} (same : p.SameCycle x y) :
    (detach p a).SameCycle (project p a x) (project p a y) := by
  obtain ⟨n, rfl⟩ := same.exists_nat_pow_eq
  clear same
  induction n with
  | zero => exact .rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact ih.trans (detach_project_step p a _ moving)

theorem detach_lifts_away (p : Perm D) (a : D) (moving : p a ≠ a)
    {x y : D} (hx : x ≠ a) (hy : y ≠ a) (same : p.SameCycle x y) :
    (detach p a).SameCycle x y := by
  simpa only [project, hx, hy, ite_false] using detach_lifts p a moving same

theorem detach_apart (p : Perm D) (a b : D) (different : b ≠ a) :
    ¬ (detach p a).SameCycle a b := by
  intro same
  obtain ⟨n, value⟩ := same.exists_nat_pow_eq
  have fixed : ∀ n : ℕ, (detach p a ^ n) a = a := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Perm.mul_apply, ih, detach_fixed]
  exact different (value.symm.trans (fixed n))

def move (p : Perm D) (a b : D) : Perm D := detach p a * swap a b

theorem move_lifts (p : Perm D) (a b : D) (moving : p a ≠ a) (different : b ≠ a)
    {x y : D} (hx : x ≠ a) (hy : y ≠ a) (same : p.SameCycle x y) :
    (move p a b).SameCycle x y :=
  PermutationCycleJoin.lift_right (detach p a) a b (detach_apart p a b different)
    (detach_lifts_away p a moving hx hy same)

theorem move_joined (p : Perm D) (a b : D) (different : b ≠ a) :
    (move p a b).SameCycle a b :=
  PermutationCycleJoin.right_joined (detach p a) a b (detach_apart p a b different)

section Labels

variable {V : Type*} [DecidableEq V]

def movedLabel (label : D → V) (a b x : D) : V :=
  if x = a then label b else label x

theorem movedLabel_project (p : Perm D) (label : D → V)
    (constant : ∀ x, label (p x) = label x) (a b x : D) (moving : p a ≠ a) :
    movedLabel label a b (project p a x) = label x := by
  by_cases ha : x = a
  · subst x
    simp only [project, ite_true, movedLabel]
    simp [moving, constant]
  · simp [project, movedLabel, ha]

theorem detach_label_constant (p : Perm D) (label : D → V)
    (constant : ∀ x, label (p x) = label x) (a : D) :
    ∀ x, label (detach p a x) = label x := by
  apply PermutationCycleJoin.constant_right p a (p.symm a) label constant
  simpa only [p.apply_symm_apply] using constant (p.symm a)

theorem movedLabel_detach_constant (p : Perm D) (label : D → V)
    (constant : ∀ x, label (p x) = label x) (a b : D) :
    ∀ x, movedLabel label a b (detach p a x) = movedLabel label a b x := by
  intro x
  by_cases ha : x = a
  · subst x
    rw [detach_fixed]
  · have away : detach p a x ≠ a := by
      intro same
      exact ha ((detach p a).injective (same.trans (detach_fixed p a).symm))
    simp only [movedLabel, ha, away, ite_false]
    exact detach_label_constant p label constant a x

theorem move_label_constant (p : Perm D) (label : D → V)
    (constant : ∀ x, label (p x) = label x) (a b : D) (different : b ≠ a) :
    ∀ x, movedLabel label a b (move p a b x) = movedLabel label a b x := by
  apply PermutationCycleJoin.constant_right (detach p a) a b (movedLabel label a b)
    (movedLabel_detach_constant p label constant a b)
  simp [movedLabel, different]

theorem move_label_cyclic (p : Perm D) (label : D → V)
    (cyclic : ∀ x y, label x = label y → p.SameCycle x y)
    (a b : D) (moving : p a ≠ a) (different : b ≠ a)
    (x y : D) (same : movedLabel label a b x = movedLabel label a b y) :
    (move p a b).SameCycle x y := by
  by_cases hx : x = a
  · subst x
    by_cases hy : y = a
    · subst y
      exact .rfl
    · have labels : label b = label y := by simpa [movedLabel, hy] using same
      exact (move_joined p a b different).trans
        (move_lifts p a b moving different different hy (cyclic b y labels))
  · by_cases hy : y = a
    · subst y
      have labels : label x = label b := by simpa [movedLabel, hx] using same
      exact (move_lifts p a b moving different hx different (cyclic x b labels)).trans
        (move_joined p a b different).symm
    · have labels : label x = label y := by simpa [movedLabel, hx, hy] using same
      exact move_lifts p a b moving different hx hy (cyclic x y labels)

theorem movedLabel_count (label : D → V) (a b : D) (v : V) :
    (Finset.univ.filter fun x => movedLabel label a b x = v).card +
      (if label a = v then 1 else 0) =
    (Finset.univ.filter fun x => label x = v).card +
      (if label b = v then 1 else 0) := by
  have split (f : D → V) :
      (Finset.univ.filter fun x => f x = v).card =
        (if f a = v then 1 else 0) +
          ((Finset.univ.erase a).filter fun x => f x = v).card := by
    rw [Finset.filter_erase]
    by_cases ha : f a = v
    · have member : a ∈ Finset.univ.filter (fun x => f x = v) := by simp [ha]
      have count := Finset.card_erase_add_one member
      simp only [ha, ite_true]
      omega
    · have absent : a ∉ Finset.univ.filter (fun x => f x = v) := by simp [ha]
      simp [ha, Finset.erase_eq_of_notMem absent]
  have outside : ((Finset.univ.erase a).filter fun x => movedLabel label a b x = v) =
      ((Finset.univ.erase a).filter fun x => label x = v) := by
    apply Finset.filter_congr
    intro x hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
    simp [movedLabel, hx]
  rw [split, split label, outside]
  simp only [movedLabel, ite_true]
  omega

end Labels

end FourColor.PermutationCycleTransfer
