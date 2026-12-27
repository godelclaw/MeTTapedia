import Mettapedia.Combinatorics.WitnessRigidity.SchurCircuitRelabel

/-!
# Two terms cannot combine at an existing ordinary direction
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

def combine (w : I → ℚ) (i j k : I) := if k = i then w i + w j else if k = j then 0 else w k

omit [Fintype I] in
theorem combine_out (w : I → ℚ) (hi : k ≠ i) (hj : k ≠ j) : combine w i j k = w k := by
  simp [combine,hi,hj]

theorem combine_value (ne : i ≠ j)
    (rewrite : w i*x i + w j*x j = (w i + w j)*x k) (sy : y i = y j) :
    tally (combine w i j) univ ((x ∘ replaceAt i k)*y) = tally w univ (x*y) := by
  let s : Finset I := {i,j}
  have eq : tally (combine w i j) s ((x ∘ replaceAt i k)*y) = tally w s (x*y) := by
    simp only [s,tally_sum,sum_pair ne,Pi.mul_apply,Function.comp_apply,replaceAt,combine,
      ite_true,ite_eq_right ne.symm,zero_mul,add_zero,sy]
    rw [← mul_assoc,← rewrite,add_mul,mul_assoc,mul_assoc]
  have rest : tally (combine w i j) sᶜ ((x ∘ replaceAt i k)*y) = tally w sᶜ (x*y) := by
    apply sum_congr rfl
    intro l hl
    have d := mem_compl.mp hl
    simp only [s,mem_insert,mem_singleton,not_or] at d
    simp [combine,replaceAt,d.1,d.2]
  rw [tally_sum,← sum_add_sum_compl s,tally_sum,← sum_add_sum_compl s]
  exact congrArg₂ (· + ·) eq rest

theorem Shortest.no_combine (p : Shortest o w A B C D E)
    (hi : i ≠ o) (hj : j ≠ o) (hk : k ≠ o) (ne : i ≠ j)
    (same : Twin (B*(C*(D*E))) i j)
    (hit : ∀ x ∈ A, w i*x i + w j*x j = (w i + w j)*x k) : False := by
  have q : Five o (combine w i j) (pull (replaceAt i k) A) B C D E := by
    refine ⟨p.a.replace hi hk,p.b,p.c,p.d,p.e,?_,orth_iff.mp ?_⟩
    · rw [combine_out w hi.symm hj.symm]
      exact p.target
    rintro _ ⟨x,hx,rfl⟩ y hy
    exact (combine_value ne (hit x hx) (same y hy)).trans (p.first x hx y hy)
  exact p.dense q j (by simp [combine,ne.symm])

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
