import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mettapedia.Combinatorics.WitnessRigidity.Covariance

/-!
# Two restrictions of a space of signed tables

A restriction keeps the ambient space and puts zero on the opposite
half. The kernel consists of the words fully supported on that half.
These words keep their order there, while arbitrary words may lose one.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Filtration

open Module

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  {f g : Finset ι → K} {Y y x : Finset ι} {i : ι} {b : Bool} {m r : ℕ}
  {U V : Submodule K (Finset ι → K)} {S : Finset (Finset ι)}

/-- The subspace of tables with all tests of size below m zero. -/
def vanishing (ι K : Type*) [Fintype ι] [DecidableEq ι] [Field K] (m : ℕ) :
    Submodule K (Finset ι → K) where
  carrier := {u | Vanishes u m}
  zero_mem' := by intro S _; simp [face]
  add_mem' := by
    intro f g hf hg S h
    simpa only [face,Pi.add_apply,sum_add_distrib] using
      (congrArg₂ (· + ·) (hf S h) (hg S h)).trans (zero_add 0)
  smul_mem' := by
    intro a f hf S h
    simpa only [face,Pi.smul_apply,smul_eq_mul,← mul_sum] using
      (congrArg (a * ·) (hf S h)).trans (mul_zero a)

omit [Fintype ι] in
theorem rank_nullity {X Z : Type*} [AddCommGroup X] [Module K X]
    [AddCommGroup Z] [Module K Z] (A : Submodule K X) [FiniteDimensional K A]
    (p : X →ₗ[K] Z) :
    finrank K (A.map p) + finrank K (A ⊓ LinearMap.ker p : Submodule K X) =
    finrank K A := by
  have e := (p.domRestrict A).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_eq,Submodule.range_subtype] at e
  exact e

/-- Membership in one of the two branches. -/
def onSide (i : ι) (b : Bool) (x : Finset ι) := decide (i ∈ x) = b

instance (i : ι) (b : Bool) (x : Finset ι) : Decidable (onSide i b x) := by
  unfold onSide
  infer_instance

/-- Keep the table on just one side of a coordinate. -/
def cut (K : Type*) [Field K] (i : ι) (b : Bool) :
    (Finset ι → K) →ₗ[K] (Finset ι → K) where
  toFun u x := if onSide i b x then u x else 0
  map_add' := by intro f g; ext x; by_cases h : onSide i b x <;> simp [h]
  map_smul' := by intro a f; ext x; by_cases h : onSide i b x <;> simp [h]

omit [Fintype ι] in
theorem cut_apply (i : ι) (b : Bool) (f : Finset ι → K) (x) :
    cut K i b f x = if onSide i b x then f x else 0 := rfl

omit [Fintype ι] in
theorem other (i : ι) (b : Bool) (x) : onSide i (!b) x ↔ ¬ onSide i b x := by
  cases b <;> simp [onSide]

omit [Fintype ι] in
theorem fixed {i : ι} {b : Bool} (k : f ∈ LinearMap.ker (cut K i (!b))) :
    cut K i b f = f := by
  funext x
  have e := congrFun (LinearMap.mem_ker.mp k) x
  by_cases h : onSide i b x <;> simp [cut_apply,other,h] at e ⊢
  exact e.symm

omit [Fintype ι] in
theorem cut_form (i : ι) (b : Bool) :
    LinearForm (fun x => if onSide i b x then (1:K) else 0) := by
  cases b
  · have one : LinearForm (fun _ : Finset ι => (1:K)) :=
      ⟨1,fun _ => 0,by simp⟩
    convert one.sub (LinearForm.bit K i) using 1
    funext x
    by_cases h : i ∈ x <;> simp [onSide,bit,h]
  · convert LinearForm.bit K i using 1
    funext x
    simp [onSide,bit]

theorem order (h : Vanishes f m) (i : ι) (b : Bool) :
    Vanishes (cut K i b f) (m-1) := by
  convert h.mul_linear (cut_form (K := K) i b) using 1
  funext x
  simp [cut_apply,mul_ite]

theorem weight_cut [DecidableEq K] (i : ι) (b : Bool) (f : Finset ι → K) :
    weight (cut K i b f) =
      ((univ.filter fun x => f x ≠ 0).filter (onSide i b)).card := by
  unfold weight
  congr 1
  ext x
  by_cases h : onSide i b x <;> simp [cut_apply,h]

theorem split [DecidableEq K] (i : ι) (b : Bool) (f : Finset ι → K) :
    weight (cut K i b f) + weight (cut K i (!b) f) = weight f := by
  rw [weight_cut, weight_cut, filter_congr (s := univ.filter fun x => f x ≠ 0)
    (fun x _ => other i b x)]
  exact card_filter_add_card_filter_not _

end Filtration

end Mettapedia.Combinatorics.WitnessRigidity
