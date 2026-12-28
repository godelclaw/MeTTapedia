import Mettapedia.Combinatorics.WitnessRigidity.IsolationList

/-!
# Finite binary equations and closure of affine filters
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Isolation
open Finset CrossRead LabelCover
open scoped Classical

noncomputable section

variable {Y J : Type*} [Fintype Y]

abbrev Equation (Y : Type*) := Seed Y (Fin 2)

def coordinate {n : ℕ} (w : Seed Y (Matrix n)) (i : Fin n) : Equation Y :=
  (w.1 i,fun j => w.2 j i)

theorem read_row {n : ℕ} (w : Seed Y (Matrix n)) (i : Fin n) (y : Bits Y) :
    label w y i = label (coordinate w i) y := by
  simp [label,coordinate,Finset.sum_apply,ite_apply]

theorem section_iff {n : ℕ} {w : Seed Y (Matrix n)} {y : Bits Y} :
    y ∈ sectionSet w ↔ ∀ i, label (coordinate w i) y = 0 := by
  simp [sectionSet,funext_iff,read_row]

theorem of_equations [Fintype J] (eqs : J → Equation Y) (F : Finset (Bits Y))
    (h : ∀ y, y ∈ F ↔ ∀ j, label (eqs j) y = 0) : Affine F := by
  let e := (Fintype.equivFin J).symm
  let w : Seed Y (Matrix (Fintype.card J)) :=
    (fun i => (eqs (e i)).1,fun j i => (eqs (e i)).2 j)
  refine ⟨_,w,?_⟩
  ext y
  rw [h,section_iff]
  constructor
  · intro hm i
    exact hm (e i)
  · intro hm j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact hm i

theorem affine_top : Affine (univ : Finset (Bits Y)) := by
  apply of_equations (fun _ : Fin 0 => (0,fun _ => 0))
  simp

theorem Affine.inter {U V : Finset (Bits Y)} (hu : Affine U) (hv : Affine V) :
    Affine (U ∩ V) := by
  obtain ⟨n,w,rfl⟩ := hu
  obtain ⟨m,v,rfl⟩ := hv
  apply of_equations (Sum.elim (coordinate w) (coordinate v))
  simp [section_iff,Sum.forall]

def cylinder (i : Y) (b : Bool) : Finset (Bits Y) :=
  univ.filter (fun y => y i = b)

@[simp] theorem mem_cylinder {i : Y} {b : Bool} {y : Bits Y} :
    y ∈ cylinder i b ↔ y i = b := by simp [cylinder]

theorem affine_cylinder (i : Y) (b : Bool) : Affine (cylinder i b) := by
  let a : Fin 2 := if b then 1 else 0
  apply of_equations (fun _ : Unit => (a,fun j => if j = i then 1 else 0))
  intro y
  simp only [mem_cylinder,LabelCover.label_single,forall_const]
  unfold a
  cases b <;> cases y i <;> decide

end

end Mettapedia.Combinatorics.WitnessRigidity.Isolation
