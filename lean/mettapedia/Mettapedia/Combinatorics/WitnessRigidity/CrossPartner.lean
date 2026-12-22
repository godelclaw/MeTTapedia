import Mettapedia.Combinatorics.WitnessRigidity.CrossNormal

/-!
# Reading off the blocks in the original columns
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Cross
open Finset Module
variable {F I Y : Type*} [Field F] [Fintype I] [DecidableEq I]
  [AddCommGroup Y] [Module F Y] {A B : I → Y}
  {c : I → Bool} {T : (I → F) →ₗ[F] I → F} {i j : I}

theorem presentation.column (p : presentation c T A B) (j : I) :
    (∑ i, entry T i j • select c A B i) + select c B A j = 0 := by
  have t := p (unit j)
  rw [Fintype.linearCombination_apply,unit,Fintype.linearCombination_apply_single,one_smul] at t
  exact t

theorem presentation.partner (p : presentation c T A B) (a : A i ≠ 0) (b : B i ≠ 0) :
    ∃ j, entry T j i ≠ 0 := by
  by_contra! h
  have u := p.column i
  simp only [h,zero_smul,sum_const_zero,zero_add] at u
  cases t : c i <;> simp [select,t,a,b] at u

theorem presentation.value (p : presentation c T A B) (h : Matching c T) (v : entry T i j ≠ 0) :
    select c B A j = (-entry T i j) • select c A B i := by
  have k := p.column j
  rw [sum_eq_single i] at k
  · rw [neg_smul]
    exact eq_neg_of_add_eq_zero_right k
  · intro l _ n
    have e : entry T l j = 0 := Classical.byContradiction fun t => n (h.unique t v)
    rw [e,zero_smul]
  · simp

theorem presentation.block (p : presentation c T A B) (h : Matching c T)
    (v : entry T i j ≠ 0) (u : c i = true) :
    A j = A i ∧ B i = (-entry T j i) • B j := by
  have t : c j = false := by simpa [u] using (h.colors v).symm
  exact ⟨by simpa [select,u,t,h.radial v u] using p.value h v,
         by simpa [select,u,t] using p.value h (h.swap v)⟩

theorem partners (p : presentation c T A B) (h : Matching c T)
    (a : A i ≠ 0) (b : B i ≠ 0) :
    ∃ j, j ≠ i ∧ A j = A i ∧ ∃ t : F, t ≠ 0 ∧ B j = t • B i := by
  obtain ⟨j,v⟩ := p.partner a b
  refine ⟨j,fun e => h.colors v (congrArg c e),?_⟩
  cases z : c i
  · have u : c j = true := by simpa [z] using h.colors v
    obtain ⟨l,r⟩ := p.block h v u
    exact ⟨l.symm,_,neg_ne_zero.mpr (h.swap v),r⟩
  · obtain ⟨l,r⟩ := p.block h (h.swap v) z
    exact ⟨l,(-entry T j i)⁻¹,inv_ne_zero (neg_ne_zero.mpr v),
      by rw [r,inv_smul_smul₀ (neg_ne_zero.mpr v)]⟩

omit [DecidableEq I] in
theorem no_partner [NeZero (2 : F)] [FiniteDimensional F Y]
    (s : Sound F A B) (a : A i ≠ 0) (b : B i ≠ 0)
    (n : ∀ j, j ≠ i → A j = A i → ∀ t : F, t ≠ 0 → B j ≠ t • B i) :
    Fintype.card I < finrank F Y := by
  classical
  by_contra! cap
  obtain ⟨c,T,_,p,h⟩ := (normal cap).mp s
  obtain ⟨j,e,r,t,v,l⟩ := partners p h a b
  exact n j e r t v l

end Mettapedia.Combinatorics.WitnessRigidity.Cross
