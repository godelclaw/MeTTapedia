import Mettapedia.Combinatorics.WitnessRigidity.SchurCircuitIndependent

/-!
# Reassigning an ordinary direction preserves cubic detection
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

def pull {J : Type*} (q : J → I) (A : Code I) : Code J :=
  A.map (LinearMap.funLeft ℚ ℚ q)

omit [Fintype I] in
theorem pull_mem {J : Type*} (q : J → I) (hx : x ∈ A) : x ∘ q ∈ pull q A :=
  ⟨x,hx,rfl⟩

omit [Fintype I] in
theorem pull_mul {J : Type*} (q : J → I) (A B : Code I) :
    pull q (A*B) = pull q A * pull q B := by
  apply le_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro a ha b hb
      exact mul_mem_mul (pull_mem q ha) (pull_mem q hb)
    intro a b ha hb
    rw [map_add]
    exact add_mem ha hb
  apply Submodule.mul_le.mpr
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  exact ⟨_,mul_mem_mul ha hb,rfl⟩

theorem Letter.pull {J : Type*} [Fintype J] (a : Letter A o) (q : J → I) (p : J)
    (fix : q p = o) (off : ∀ i, i ≠ p → q i ≠ o) : Letter (SchurCode.pull q A) p := by
  refine ⟨pull_mem q a.one,?_⟩
  obtain ⟨x,hx,ne⟩ := a.spike
  obtain ⟨m,z⟩ := mem_cut.mp hx
  rw [← pull_mul,← pull_mul]
  exact ⟨x ∘ q,mem_cut.mpr ⟨pull_mem q m,fun i hi =>
    z _ (ordinary_iff.mpr (off _ (ordinary_iff.mp hi)))⟩,by simpa [fix] using ne⟩

def replaceAt (i k j : I) := if j = i then k else j

theorem Letter.replace (a : Letter A o) (hi : i ≠ o) (hk : k ≠ o) :
    Letter (SchurCode.pull (replaceAt i k) A) o :=
  a.pull _ _ (by simp [replaceAt,hi.symm])
    (fun j hj => by by_cases e : j = i <;> simp [replaceAt,e,hk,hj])

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
