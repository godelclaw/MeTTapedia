import Mettapedia.Combinatorics.WitnessRigidity.CrossSelection

/-!
# Rigidity of balanced graphs

A graph of a linear map in independently swapped coordinate pairs is
balanced exactly when the nonzero off-diagonal entries form pairs
of opposite orientations, with a prescribed radial coefficient.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Cross
open Finset
variable {F I : Type*} [Field F] [DecidableEq I]
  {c : I → Bool} {T : (I → F) →ₗ[F] I → F} {i j k : I}

def Graph (c : I → Bool) (T : (I → F) →ₗ[F] I → F) :=
  ∀ x, Balanced (select c (T x) x) (select c x (T x))

def unit (i : I) : I → F := Pi.single i 1

def entry (T : (I → F) →ₗ[F] I → F) (i j : I) := T (unit j) i

theorem entry_def (T : (I → F) →ₗ[F] I → F) (i j : I) : entry T i j = T (unit j) i := rfl

omit [DecidableEq I] in
theorem Graph.partner (h : Graph c T) {x : I → F} (a : x i ≠ 0) (b : T x i ≠ 0) :
    ∃ j, j ≠ i ∧ x j ≠ 0 ∧ T x j ≠ 0 ∧
      (if c j then T x j else x j) = -(if c i then T x i else x i) := by
  obtain ⟨j,n,e,l⟩ := h x i (by cases q : c i <;> simp [select,q,a,b])
    (by cases q : c i <;> simp [select,q,a,b])
  have t : select c (T x) x j ≠ 0 := by
    rw [e,neg_ne_zero]
    cases q : c i <;> simp [select,q,a,b]
  refine ⟨j,n,?_,?_,e⟩ <;> cases q : c j <;> simp [select,q] at t l <;> assumption

theorem Graph.diagonal (h : Graph c T) (i : I) : entry T i i = 0 := by
  by_contra v
  obtain ⟨j,n,m,_⟩ := h.partner (x := unit i) (i := i) (by simp [unit]) v
  exact m (Pi.single_eq_of_ne n _)

theorem Graph.pair (h : Graph c T) (v : entry T i j ≠ 0) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    entry T j i ≠ 0 ∧
    (if c j then a * entry T j i else b) = -(if c i then b * entry T i j else a) := by
  have n : i ≠ j := by rintro rfl; exact v (h.diagonal _)
  let x : I → F := a • unit i + b • unit j
  have xi : x i = a := by simp [x,unit,n]
  have xj : x j = b := by simp [x,unit,n.symm]
  have ti : T x i = b * entry T i j := by
    simp only [x,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,← entry_def,
      h.diagonal,mul_zero,zero_add]
  have tj : T x j = a * entry T j i := by
    simp only [x,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,← entry_def,
      h.diagonal,mul_zero,add_zero]
  obtain ⟨k,ne,m,g,e⟩ := h.partner (i := i) (x := x) (xi ▸ ha) (by rw [ti];exact mul_ne_zero hb v)
  have f : k = j := by
    by_contra u
    exact m (by simp [x,unit,ne,u])
  subst k
  rw [tj] at g
  rw [tj,ti,xj,xi] at e
  exact ⟨right_ne_zero_of_mul g,e⟩

theorem Graph.reverse (h : Graph c T) (v : entry T i j ≠ 0) : entry T j i ≠ 0 :=
  (h.pair v 1 1 one_ne_zero one_ne_zero).1

theorem Graph.radial (h : Graph c T) (v : entry T i j ≠ 0)
    (a : c i = true) (b : c j = false) : entry T i j = -1 := by
  have e := (h.pair v 1 1 one_ne_zero one_ne_zero).2
  simp only [a,b,Bool.false_eq_true,↓reduceIte,one_mul] at e
  exact neg_injective (by rw [neg_neg,e])

variable [NeZero (2 : F)]

theorem Graph.opposite (h : Graph c T) (v : entry T i j ≠ 0) : c i ≠ c j := by
  have e := (h.pair v 1 1 one_ne_zero one_ne_zero).2
  have f := (h.pair v 1 (-1) one_ne_zero (neg_ne_zero.mpr one_ne_zero)).2
  have n : (1 : F) ≠ -1 := by
    intro g
    exact NeZero.ne (2 : F) (by rw [← one_add_one_eq_two]; exact eq_neg_iff_add_eq_zero.mp g)
  intro g
  rw [g] at e f
  cases t : c j
  · simp [t,n] at e
  · simp [t] at e f
    have d : (-1 : F) * entry T i j = 1 * entry T i j := by
      simp only [neg_one_mul,one_mul]
      exact e.symm.trans f
    exact n (mul_right_cancel₀ v d.symm)

end Mettapedia.Combinatorics.WitnessRigidity.Cross
