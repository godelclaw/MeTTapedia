import Mettapedia.Combinatorics.WitnessRigidity.TriggerEquality

/-!
# Reading the singleton trace of a Boolean output filter
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {E : Type} [Fintype E] {r : ℕ} {a : Setting E r}
variable {F : Column E r} {P : Finset E → Prop} {e : E}

def bitsOf (T : Finset (Site E r)) : Word E r := fun j => decide (j ∈ T)

def setsOf (F : Column E r) :=
  univ.filter fun T => bitsOf T ∈ F

omit [Fintype E] in
theorem bits_true {T : Finset (Site E r)} {j : Site E r} :
    bitsOf T j = true ↔ j ∈ T := by simp [bitsOf]

omit [Fintype E] in
theorem bits_inj : Function.Injective (bitsOf (E := E) (r := r)) := by
  intro T U h
  ext i
  rw [← bits_true,h,bits_true]

theorem bits_onto (w : Word E r) : ∃ T, bitsOf T = w := by
  refine ⟨univ.filter (fun j => w j = true),?_⟩
  funext j
  simp [bitsOf]

theorem sets_inj : Function.Injective (setsOf (E := E) (r := r)) := by
  intro F G h
  ext w
  obtain ⟨T,rfl⟩ := bits_onto w
  simpa [setsOf] using Finset.ext_iff.mp h T

theorem mem_sets {T : Finset (Site E r)} : T ∈ setsOf F ↔ bitsOf T ∈ F := by
  simp [setsOf]

theorem centers (a : Setting E r) : bitsOf (passive a) = center a := by
  funext j
  simp [bitsOf,center,mem_passive]

theorem single_iff {T : Finset (Site E r)} :
    Single a (bitsOf T) e ↔ ∃ j : Site E r, j.1 = e ∧ active a ∩ T = {j} := by
  have hh (i : Site E r) : Hit a (bitsOf T) i ↔ i ∈ active a ∩ T := by
    simp [Hit,bits_true,mem_active]
  simp only [Single,hh]
  constructor
  · rintro ⟨i,he,hi,hu⟩
    exact ⟨i,he,Subset.antisymm (fun j hj => mem_singleton.mpr (hu j hj))
      (singleton_subset_iff.mpr hi)⟩
  rintro ⟨i,he,hu⟩
  exact ⟨i,he,hu.symm ▸ mem_singleton_self _,fun j hj => mem_singleton.mp (hu ▸ hj)⟩

def absent (T : Finset (Site E r)) := univ.filter fun e => ∀ j ∈ T, j.1 ≠ e

theorem missing_eq (hd : center a ∈ F) : missing F a = absent (hits (setsOf F) (active a)) := by
  ext e
  rw [mem_missing,and_iff_right hd,absent,mem_filter,and_iff_right (mem_univ _)]
  constructor
  · intro hn j hj he
    obtain ⟨T,ht,hu⟩ := hit.mp hj
    exact hn ⟨_,mem_sets.mp ht,single_iff.mpr ⟨j,he,by convert hu using 1; congr 3; apply Subsingleton.elim⟩⟩
  rintro h ⟨w,hw,hs⟩
  obtain ⟨T,rfl⟩ := bits_onto w
  obtain ⟨j,he,hu⟩ := single_iff.mp hs
  exact h j (hit.mpr ⟨T,mem_sets.mpr hw,by convert hu using 1; congr 3; apply Subsingleton.elim⟩) he

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
