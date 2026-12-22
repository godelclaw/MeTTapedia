import Mettapedia.Combinatorics.WitnessRigidity.CrossSharp

/-!
# Proportional nonzero vertical columns identify a unique pair
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Turn
open Finset Module Cross Cross.Ternary
variable {I Y : Type*} [AddCommGroup Y] [Module F Y]

def along (x y : Y) := ∃ t : F, t ≠ 0 ∧ x = t • y

variable {x y z : Y}

theorem along.symm (h : along x y) : along y x := by
  obtain ⟨t,n,rfl⟩ := h
  exact ⟨t⁻¹, inv_ne_zero n, (inv_smul_smul₀ n _).symm⟩

theorem along.trans (h : along x y) (k : along y z) : along x z := by
  obtain ⟨t,n,rfl⟩ := h
  obtain ⟨u,m,rfl⟩ := k
  exact ⟨t*u,mul_ne_zero n m,mul_smul _ _ _ |>.symm⟩

theorem along.ne (h : along x y) (n : y ≠ 0) : x ≠ 0 := by
  obtain ⟨t,m,rfl⟩ := h
  exact smul_ne_zero m n

variable {A D : I → Y} {i j k : I}

structure Link (D : I → Y) (i j : I) : Prop where
  diff : j ≠ i
  nz : D i ≠ 0
  rel : along (D j) (D i)

theorem Link.symm (h : Link D i j) : Link D j i :=
  ⟨h.diff.symm,h.rel.ne h.nz,h.rel.symm⟩

theorem Link.transfer {D' : I → Y} (h : Link D i j) (a : D' i = D i)
    (b : D' j = D j) : Link D' i j :=
  ⟨h.diff,a ▸ h.nz,by rw [a,b]; exact h.rel⟩

variable [Fintype I] [DecidableEq I] {c : I → Bool} {T : (I → F) →ₗ[F] I → F}

theorem unique_index {v : I → Y} (ind : LinearIndependent F v) (e : along (v i) (v j)) :
    i = j := by
  obtain ⟨t,_,e⟩ := e
  have r : unit i = t • (unit j : I → F) := by
    apply ind.fintypeLinearCombination_injective
    simpa [unit,map_smul,Fintype.linearCombination_apply_single] using e
  by_contra n
  have z := congrFun r i
  simp [unit,n] at z

theorem locate (ind : LinearIndependent F (select c A D))
    (p : presentation c T A D) (h : Matching c T) (n : D i ≠ 0) :
    ∃ k, c k = false ∧ along (D i) (select c A D k) ∧ (i = k ∨ entry T k i ≠ 0) := by
  cases b : c i
  · exact ⟨i,b,⟨1,one_ne_zero,by simp [select,b]⟩,Or.inl rfl⟩
  have a : A i ≠ 0 := by simpa [select,b] using ind.ne_zero i
  obtain ⟨j,r⟩ := p.partner a n
  have w : c j = false := by simpa [b] using h.colors r
  exact ⟨j,w,⟨_,neg_ne_zero.mpr r,by simpa [select,b,w] using p.value h r⟩,Or.inr r⟩

theorem edge (ind : LinearIndependent F (select c A D))
    (p : presentation c T A D) (h : Matching c T) (l : Link D i j) :
    entry T i j ≠ 0 := by
  obtain ⟨u,_,a,r⟩ := locate ind p h l.nz
  obtain ⟨v,_,b,s⟩ := locate ind p h l.symm.nz
  obtain rfl : v = u := unique_index ind (b.symm.trans (l.rel.trans a))
  rcases r with rfl|r <;> rcases s with rfl|s
  · exact False.elim (l.diff rfl)
  · exact s
  · exact h.swap r
  · exact False.elim (l.diff (h.unique (h.swap s) (h.swap r)))

end Mettapedia.Combinatorics.WitnessRigidity.Turn
