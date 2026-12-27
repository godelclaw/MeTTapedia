import Mettapedia.Combinatorics.WitnessRigidity.SchurEntryModel

/-!
# Homogeneous cubics give spikes in the third product power
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I J K L M N : Type*} [Fintype I] {w : I → ℚ}
variable {a : J → ℚ} {b : K → ℚ} {c : L → ℚ} {d : M → ℚ} {e : N → ℚ}
variable {x : I → J → ℚ} {y : I → K → ℚ} {z : I → L → ℚ}
variable {u : I → M → ℚ} {v : I → N → ℚ}

def coordinates (J : Type*) : Code (J → ℚ) := span ℚ (Set.range fun j (v : J → ℚ) => v j)

def Separated (a : J → ℚ) (x : I → J → ℚ) : Prop :=
  ∃ F ∈ coordinates J * coordinates J * coordinates J, F a ≠ 0 ∧ ∀ i, F (x i) = 0

def adjoin (a : J → ℚ) (x : I → J → ℚ) (i : Option I) : J → ℚ := i.elim a x

omit [Fintype I] in
theorem pull_coordinates (a : J → ℚ) (x : I → J → ℚ) :
    pull (adjoin a x) (coordinates J) ≤ observations a x := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  have eq : LinearMap.funLeft ℚ ℚ (adjoin a x) (fun v => v j) = observe a x j := by
    funext i
    cases i <;> rfl
  change _ ∈ Submodule.comap _ _
  rw [Submodule.mem_comap,eq]
  exact observed _ _ _

omit [Fintype I] in
theorem code_mul_mono {T : Type*} {A B C D : Code T} (a : A ≤ C) (b : B ≤ D) :
    A*B ≤ C*D := Submodule.mul_le.mpr (fun _ hx _ hy => mul_mem_mul (a hx) (b hy))

theorem Separated.spike (h : Separated a x) : Spike (observations a x) none := by
  obtain ⟨F,m,n,z⟩ := h
  have e := pull_mem (adjoin a x) m
  rw [pull_mul,pull_mul] at e
  have le := pull_coordinates a x
  refine ⟨_,mem_cut.mpr ⟨code_mul_mono (code_mul_mono le le) le e,?_⟩,n⟩
  intro i hi
  cases i with
  | none => exact (ordinary_iff.mp hi rfl).elim
  | some i => exact z i

theorem Entries.lower (h : Entries a b c d e x y z u v w)
    (ax : Separated a x) (by' : Separated b y) (cz : Separated c z)
    (du : Separated d u) (ev : Separated e v) : 14 ≤ Fintype.card I := by
  have cmp := general_lower ax.spike by'.spike cz.spike du.spike ev.spike
    (show weights w none ≠ 0 from neg_ne_zero.mpr one_ne_zero) h.relation
  rw [Fintype.card_option] at cmp
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
