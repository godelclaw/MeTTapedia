import Mettapedia.Combinatorics.WitnessRigidity.JointTestMarginals
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# An eliminable coefficient in an overcomplete family
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DecisionObserver
open Finset JointTest
open scoped Classical

variable {I X Y Z A : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype A] [Nonempty A]

noncomputable section

variable {s : Finset I} {V : I → A → ℝ}

omit [Nonempty A] in
theorem dependent (V : I → A → ℝ) (h : Fintype.card A < s.card) :
    ∃ c : I → ℝ, (∃ i ∈ s, 0 < c i) ∧ ∀ a, ∑ i ∈ s, c i * V i a = 0 := by
  let v (i : ↥s) := V i.val
  have hn : ¬ LinearIndependent ℝ v := by
    intro hi
    exact h.not_ge (by simpa using hi.fintype_card_le_finrank)
  rw [Fintype.linearIndependent_iff] at hn
  push Not at hn
  obtain ⟨g,hg,i,hi⟩ := hn
  let u (j : I) := if hj : j ∈ s then g ⟨j,hj⟩ else 0
  have he (j : ↥s) : u j = g j := dite_eq_left j.property
  have hu (a : A) : ∑ j ∈ s, u j * V j a = 0 := by
    rw [← sum_coe_sort]
    have ha := congrFun hg a
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,v] at ha
    simpa only [he] using ha
  rcases hi.lt_or_gt with hneg|hpos
  · refine ⟨fun j => -u j,⟨i.val,i.property,by simpa [he]⟩,?_⟩
    intro a
    simp only [neg_mul,sum_neg_distrib,hu,neg_zero]
  exact ⟨u,⟨i.val,i.property,by rw [he]; exact hpos⟩,hu⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.DecisionObserver
