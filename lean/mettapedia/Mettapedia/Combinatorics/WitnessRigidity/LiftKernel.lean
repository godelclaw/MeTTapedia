import Mettapedia.Combinatorics.WitnessRigidity.LiftTriangle

/-!
# Two scalar tests recover the coefficients of a relation

The correction direction is a column in its own right. Including that
column saves one dimension in the bound. A nonzero coefficient in a
dependency must be in one of two proportionality classes.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Lift.Tests

variable {I Y : Type*} [DecidableEq I] [AddCommGroup Y] [Module F Y]
  (T : Tests I Y) {C : Finset I} {p : Vec I} {θ : F} {i : I}

def ConstantOn (t : F → F) : Prop :=
  ∀ a i, T.marked a i → t a ≠ a ∧
    ∀ j, T.marked a j → i ≠ j → T.label i j = t a

def Relation (C : Finset I) (p : Vec I) (θ : F) : Prop :=
  ∀ i ∈ C, p i • T.diag i =
    (θ - ∑ j ∈ C.erase i, p j * T.label i j) • T.dir i

theorem scalar (r : T.Relation C p θ) (hi : i ∈ C) (nz : p i ≠ 0) :
    ∃ a : F, T.marked a i := by
  refine ⟨(p i)⁻¹ * (θ - ∑ j ∈ C.erase i, p j * T.label i j),?_⟩
  unfold marked
  rw [mul_smul,← r i hi,inv_smul_smul₀ nz]

open scoped Classical in
noncomputable def group (C : Finset I) (a : F) := C.filter (T.marked a)

omit [DecidableEq I] in
@[simp] theorem in_group (C : Finset I) (a : F) :
    i ∈ T.group C a ↔ i ∈ C ∧ T.marked a i := by
  classical
  simp [group]

theorem total {t : F → F} (u : T.ConstantOn t) (r : T.Relation C p θ)
    (hi : i ∈ C) {a : F} (h : T.marked a i) :
    t a * (∑ j ∈ T.group C a, p j) =
    p i * t a + ∑ j ∈ C.erase i, p j * T.label i j := by
  classical
  rw [mul_sum,← add_sum_erase _ _ (show i ∈ T.group C a by simp [hi,h]),mul_comm (t a)]
  congr 1
  have sub : (T.group C a).erase i ⊆ C.erase i := erase_subset_erase _ (filter_subset _ _)
  refine (sum_congr (g := fun j => p j*T.label i j) rfl ?_).trans (sum_subset sub ?_)
  · intro j hj
    obtain ⟨ne,g⟩ := mem_erase.mp hj
    rw [(u a i h).2 j ((T.in_group ..).mp g).2 (Ne.symm ne),mul_comm]
  intro j hj nj
  by_cases z : p j = 0
  · rw [z,zero_mul]
  obtain ⟨ne,hj⟩ := mem_erase.mp hj
  obtain ⟨b,g⟩ := T.scalar r hj z
  have d : a ≠ b := by rintro rfl; exact nj (by simp [ne,hj,g])
  rw [T.across h g d,mul_zero]

theorem kill {t : F → F} (u : T.ConstantOn t) (r : T.Relation C p θ)
    (check : ∀ a : F, a ≠ 0 → θ = t a * ∑ j ∈ T.group C a, p j) :
    (∀ i ∈ C, p i = 0) ∧ θ = 0 := by
  have vanish (i) (hi : i ∈ C) : p i = 0 := by
    by_contra nz
    obtain ⟨a,h⟩ := T.scalar r hi nz
    have e := r i hi
    rw [check a (T.nonzero h),T.total u r hi h,add_sub_cancel_right,mul_smul] at e
    have g : T.marked (t a) i := smul_right_injective Y nz e
    exact (u _ _ h).1 (T.unique g h)
  refine ⟨vanish,?_⟩
  rw [check 1 one_ne_zero,sum_eq_zero (fun j hj => vanish j ((T.in_group ..).mp hj).1),mul_zero]

end Mettapedia.Combinatorics.WitnessRigidity.Lift.Tests
