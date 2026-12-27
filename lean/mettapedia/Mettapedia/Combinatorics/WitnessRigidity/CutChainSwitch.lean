import Mettapedia.Combinatorics.WitnessRigidity.CutChainPrefix

/-!
# A local test for excluding product vectors
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CutChain
open Finset Submodule Module
open scoped Classical

variable {K I J T : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype J] [Fintype T]

noncomputable section

variable {F : (I → J) → K} {c : T → K} {a : T → I → J → K} {s b : Finset I}

/-- Each row is a multiple of another whose hybrid with it vanishes.
The multiplier and hybrid can depend on the input. -/
def Switches (F : (I → J) → K) (s : Finset I) : Prop :=
  ∀ x, ∃ z : I → J, ∃ p : Finset I, ∃ r : K,
    ∀ y, sectionOf F s y x = r * sectionOf F s y z ∧
      sectionOf F s y (joinAt p z x) = 0

omit [Fintype I] [Fintype J] in
theorem hybrid (p : Finset I) {a : I → J → K} {x z : I → J}
    (u : productOn s a x ≠ 0) (v : productOn s a z ≠ 0) :
    productOn s a (joinAt p z x) ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i hi
  by_cases e : i ∈ p
  · simpa only [joinAt,ite_eq_left e] using prod_ne_zero_iff.mp v i hi
  simpa only [joinAt,ite_eq_right e] using prod_ne_zero_iff.mp u i hi

theorem Switches.excludes (h : Switches F s) : Excludes F s := by
  intro a ne mem
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ne
  change productOn s a x ≠ 0 at hx
  obtain ⟨z,p,r,g⟩ := h x
  obtain ⟨w,e⟩ := (mem_span_range_iff_exists_fun K).mp mem
  have q (v : I → J) : productOn s a v = ∑ y, w y * sectionOf F s y v := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using (congrFun e v).symm
  have b : productOn s a z ≠ 0 := by
    have d : productOn s a x = r * productOn s a z := by
      rw [q,q z,mul_sum]
      exact sum_congr rfl fun y _ => by rw [(g y).1,mul_left_comm]
    exact right_ne_zero_of_mul (d ▸ hx)
  apply hybrid p hx b
  rw [q]
  exact sum_eq_zero fun y _ => by rw [(g y).2,mul_zero]

end

end Mettapedia.Combinatorics.WitnessRigidity.CutChain
