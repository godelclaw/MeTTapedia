import Mettapedia.Combinatorics.WitnessRigidity.SchurFiveSimple

/-!
# Five cubic separators require at least fourteen ordinary columns
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

universe u

/-- An interpolation identity holding on all products needs at least
fourteen terms if each factor can isolate the target with a cubic. -/
theorem five_lower (n : ℕ) {J : Type u} [Fintype J] {p : J} {a : J → ℚ}
    {P Q R V W : Code J} (h : Five p a P Q R V W) (count : Fintype.card J = n) :
    15 ≤ n := by
  induction n using Nat.strong_induction_on generalizing J with
  | h n ih =>
    by_contra! small
    by_cases minimal : Dense p
    · have eq := ordinary_size p
      exact Shortest.impossible (show Shortest p a P Q R V W from ⟨h,by omega,minimal⟩)
    obtain ⟨s,lt,i,b,A,B,C,D,E,r⟩ := smaller_of_sparse minimal
    have le := ih s.card (lt.trans_eq count) r (Fintype.card_coe s)
    omega

theorem Five.lower (h : Five o w A B C D E) : 14 ≤ (Ordinary o).card := by
  have cmp := five_lower _ h rfl
  have size := ordinary_size o
  omega

/-- The measured quantity is support, not the number of labelled slots. -/
theorem Five.support (h : Five o w A B C D E) :
    14 ≤ ((Ordinary o).filter fun i => w i ≠ 0).card := by
  have m := mem_supp.mpr h.target
  have k := h.restrictTo m (fun _ n => not_not.mp (mt mem_supp.mpr n))
  have ge := five_lower (supp w).card k (Fintype.card_coe _)
  have e : (Ordinary o).filter (fun i => w i ≠ 0) = (supp w).erase o := by
    ext i
    simp [mem_supp]
  rw [e,card_erase_of_mem m]
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
