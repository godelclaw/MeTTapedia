import Mettapedia.Combinatorics.WitnessRigidity.SchurMergeBound

/-!
# Columns of a code normalized by the constant word
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

def Twin (A : Code I) (i j : I) := ∀ x ∈ A, x i = x j

def column (A : Code I) (i : I) : ↥A → ℚ := fun x => x.val i

def Cell (A : Code I) (i : I) := univ.filter (Twin A i)

abbrev Ordinary (o : I) := univ.erase o

structure Letter (A : Code I) (o : I) : Prop where
  one : 1 ∈ A
  spike : Detect (A*A*A) (Ordinary o) o

omit [Fintype I] in
theorem twin_iff : Twin A i j ↔ column A i = column A j :=
  ⟨fun h => funext fun x => h x x.property,fun h x hx => congrFun h ⟨x,hx⟩⟩

omit [Fintype I] in
theorem Twin.symm (h : Twin A i j) : Twin A j i := fun x hx => (h x hx).symm

omit [Fintype I] in
theorem Twin.trans (h : Twin A i j) (k : Twin A j o) : Twin A i o :=
  fun x hx => (h x hx).trans (k x hx)

omit [Fintype I] in
theorem twin_self (A : Code I) (i : I) : Twin A i i := fun _ _ => rfl

omit [Fintype I] in
theorem Twin.mul (a : Twin A i j) (b : Twin B i j) : Twin (A*B) i j := by
  intro z hz
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro x hx y hy
    rw [Pi.mul_apply,Pi.mul_apply,a x hx,b y hy]
  intro x y hx hy
  rw [Pi.add_apply,Pi.add_apply,hx,hy]

omit [Fintype I] in
theorem not_twin (one : 1 ∈ A) : ¬Twin A i j ↔ Detect A {j} i := by
  constructor
  · intro h
    unfold Twin at h
    push Not at h
    obtain ⟨x,hx,ne⟩ := h
    exact ⟨_,mem_cut.mpr ⟨sub_mem hx (A.smul_mem (x j) one),by simp⟩,by simpa using sub_ne_zero.mpr ne⟩
  rintro ⟨x,hx,ne⟩ same
  obtain ⟨a,z⟩ := mem_cut.mp hx
  exact ne ((same x a).trans (z j (mem_singleton_self j)))

theorem mem_cell : j ∈ Cell A i ↔ Twin A i j := by simp [Cell]

theorem cell_self (A : Code I) (i : I) : i ∈ Cell A i := mem_cell.mpr (twin_self A i)

theorem ordinary_iff : i ∈ Ordinary o ↔ i ≠ o := by simp [Ordinary]

theorem Letter.full (a : Letter A o) : Full A := Full.of_one a.one

theorem Letter.distinct (a : Letter A o) (hi : i ≠ o) : ¬Twin A i o := by
  intro h
  obtain ⟨x,hx,nz⟩ := a.spike
  obtain ⟨c,z⟩ := mem_cut.mp hx
  exact nz (((h.mul h).mul h).symm x c |>.trans (z _ (ordinary_iff.mpr hi)))

theorem Letter.cell (a : Letter A o) (hi : i ≠ o) : Cell A i ⊆ Ordinary o := by
  intro j hj
  rw [ordinary_iff]
  rintro rfl
  exact a.distinct hi (mem_cell.mp hj)

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
