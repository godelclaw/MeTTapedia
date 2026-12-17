import Mettapedia.Combinatorics.WitnessRigidity.ParityResample

/-!
# An exact factor two from a zero column

Flip the sign on a specified nonzero column together with a
zero column in its block. The two sums are different yet have
the same image modulo the specified line.
-/

open Finset Module
open scoped BigOperators
namespace Mettapedia.Combinatorics.WitnessRigidity.Concentration

variable {V X B J : Type*} [AddCommGroup V] [Module F V]
  [Fintype X] [Fintype B] [Fintype J] [DecidableEq B] [DecidableEq J]

theorem paired_bound (L : X → V) (φ : X → X) (U : Submodule F V) (z : V)
    (inv : Function.Involutive φ)
    (pair : ∀ x, L (φ x) - L x ∈ U ∧ L (φ x) - L x ≠ 0) :
    (𝔼 x, hit (L x = z)) ≤ (1/2 : ℝ) * 𝔼 x, hit (U.mkQ (L x) = U.mkQ z) := by
  let ψ : Bool → X → X := fun b x => if b then φ x else x
  refine resample _ _ ψ _ ?_ ?_ ?_
  · rintro (_|_) x <;> simp [ψ,inv x]
  · intro y x eq
    rw [← eq,eq_comm]
    cases y
    · rfl
    exact (Submodule.Quotient.eq U).mpr (pair x).1
  intro x _
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
  by_cases h : L x = z
  · have ne : L (φ x) ≠ z := fun e => (pair x).2 (by rw [h,e,sub_self])
    norm_num [ψ,h,ne]
  by_cases e : L (φ x) = z <;> norm_num [ψ,h,e]

def twoMask (i j : J) (ne : i ≠ j) : Masks J :=
  ⟨fun k => decide (k ∈ ({i,j} : Finset J)),by
    rw [← prod_subset (subset_univ ({i,j} : Finset J))]
    · rw [prod_insert (by simpa using ne),prod_singleton]
      simp [spin]
    intro k _ h
    simp [h,spin]⟩

def toggle (b : B) (i j : J) (ne : i ≠ j) (x : B → Masks J) (c : B) :=
  if c = b then shift (twoMask i j ne) (x c) else x c

omit [Fintype B] in
theorem toggle_twice (b : B) (i j : J) (ne : i ≠ j) :
    Function.Involutive (toggle b i j ne) := by
  intro x
  funext c
  by_cases h : c = b <;> simp [toggle,h,shift_twice _ (x b)]

variable {a : B → J → V} {b : B} {i j : J}

theorem toggle_change (ne : i ≠ j) (zero : a b j = 0) (x : B → Masks J) :
    randomSum a (toggle b i j ne x) - randomSum a x =
      (spin F ((x b).val i ^^ true) - spin F ((x b).val i)) • a b i := by
  unfold randomSum
  rw [← sum_sub_distrib,sum_eq_single b]
  · rw [← sum_sub_distrib,sum_eq_single i]
    · simp [sub_smul,toggle,shift,twoMask]
    · intro k _ hk
      by_cases h : k = j
      · simp [h,zero]
      simp [toggle,shift,twoMask,h,hk]
    simp
  · intro c _ h
    simp [toggle,h]
  simp

theorem zero_bound (nz : a b i ≠ 0) (zero : a b j = 0) (z : V) :
    let U := Submodule.span F {a b i}
    (𝔼 x, hit (randomSum a x = z)) ≤ (1/2 : ℝ)^finrank F U *
      𝔼 x, hit (U.mkQ (randomSum a x) = U.mkQ z) := by
  have ne : i ≠ j := by rintro rfl; contradiction
  dsimp only
  rw [finrank_span_singleton nz,pow_one]
  refine paired_bound _ _ _ _ (toggle_twice b i j ne) fun x => ?_
  rw [toggle_change ne zero]
  refine ⟨Submodule.smul_mem _ _ (Submodule.subset_span (by simp)),smul_ne_zero ?_ nz⟩
  cases (x b).val i <;> decide

end Mettapedia.Combinatorics.WitnessRigidity.Concentration
