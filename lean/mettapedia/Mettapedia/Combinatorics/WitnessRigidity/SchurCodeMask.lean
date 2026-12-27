import Mettapedia.Combinatorics.WitnessRigidity.SchurCodeRank

/-!
# Any stable multiplier gives the masks of all its fibres
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g : I → ℚ}
variable [Fintype I]

def mask (s : Finset I) : I → ℚ := fun i => if i ∈ s then 1 else 0

def level (x : I → ℚ) (a : ℚ) : Finset I := univ.filter (fun i => x i = a)

omit [Fintype I] in
theorem mask_on {s : Finset I} {i : I} (h : i ∈ s) : mask s i = 1 := by simp [mask,h]

omit [Fintype I] in
theorem mask_off {s : Finset I} {i : I} (h : i ∉ s) : mask s i = 0 := by simp [mask,h]

theorem mem_level {i : I} {a : ℚ} : i ∈ level x a ↔ x i = a := by simp [level]

omit [Fintype I] in
theorem interpolate (stable : Stable A x) (a : ℚ) (s : Finset I) :
    ∃ y, Stable A y ∧ (∀ i, x i = a → y i = 1) ∧ (∀ i ∈ s, x i ≠ a → y i = 0) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,stable_one _,by simp,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨y,hy,yes,no⟩ := ih
    by_cases h : x j = a
    · refine ⟨y,hy,yes,?_⟩
      intro i m ne
      rcases mem_insert.mp m with rfl | m
      · contradiction
      exact no _ m ne
    let l := (a - x j)⁻¹ • (x - (x j) • (1 : I → ℚ))
    have hl : Stable A l := (stable.sub ((stable_one A).smul (x j))).smul _
    refine ⟨y*l,hy.mul hl,?_,?_⟩
    · intro i e
      simp only [l,Pi.mul_apply,yes i e,one_mul,Pi.smul_apply,Pi.sub_apply,Pi.one_apply,
        smul_eq_mul,mul_one,e]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm h))
    intro i m ne
    rcases mem_insert.mp m with rfl | m
    · simp [l]
    simp [no i m ne]

theorem Stable.fiber (h : Stable A x) (a : ℚ) : Stable A (mask (level x a)) := by
  obtain ⟨y,hy,yes,no⟩ := interpolate h a univ
  have eq : mask (level x a) = y := by
    funext i
    by_cases e : x i = a
    · exact (mask_on (mem_level.mpr e)).trans (yes i e).symm
    exact (mask_off (mt mem_level.mp e)).trans (no i (mem_univ i) e).symm
  rwa [eq]

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
