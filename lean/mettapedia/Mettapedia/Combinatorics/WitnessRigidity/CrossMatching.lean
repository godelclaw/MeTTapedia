import Mettapedia.Combinatorics.WitnessRigidity.CrossGraph

/-!
# The exceptional two-site blocks form a matching

The only obstruction left after checking pairs is a fork. If the
shared vertex carries the free radial variable, cancel its other
coordinate. Otherwise add two unit radial contributions there.
Either operation contradicts balance.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Cross
open Finset
variable {F I : Type*} [Field F] [DecidableEq I]
  {c : I → Bool} {T : (I → F) →ₗ[F] I → F} {i j k : I}

structure Matching (c : I → Bool) (T : (I → F) →ₗ[F] I → F) : Prop where
  swap : ∀ ⦃i j⦄, entry T i j ≠ 0 → entry T j i ≠ 0
  colors : ∀ ⦃i j⦄, entry T i j ≠ 0 → c i ≠ c j
  radial : ∀ ⦃i j⦄, entry T i j ≠ 0 → c i = true → entry T i j = -1
  unique : ∀ ⦃i j k⦄, entry T i j ≠ 0 → entry T k j ≠ 0 → i = k

variable [NeZero (2 : F)]

theorem Graph.unique (h : Graph c T) (v : entry T i j ≠ 0) (w : entry T k j ≠ 0) :
    i = k := by
  by_contra n
  have ij : i ≠ j := by rintro rfl; exact v (h.diagonal _)
  have kj : k ≠ j := by rintro rfl; exact w (h.diagonal _)
  have ci := h.opposite v
  have ck := h.opposite w
  have same : c i = c k := by revert ci ck; cases c i <;> cases c k <;> cases c j <;> simp
  have ik : entry T i k = 0 := Classical.byContradiction fun a => h.opposite a same
  have ki : entry T k i = 0 := Classical.byContradiction fun a => h.opposite a same.symm
  let z : F := if c j then 1 else -(entry T j i / entry T j k)
  let x : I → F := unit j + unit i + z • unit k
  have xi : x i = 1 := by simp [x,unit,ij,n]
  have xk : x k = z := by simp [x,unit,kj,Ne.symm n]
  have ti : T x i = entry T i j := by
    simp only [x,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,← entry_def,
      h.diagonal,ik,mul_zero,add_zero]
  have tk : T x k = entry T k j := by
    simp only [x,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,← entry_def,
      h.diagonal,ki,mul_zero,add_zero]
  have tj : T x j = entry T j i + z * entry T j k := by
    simp only [x,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,← entry_def,
      h.diagonal,zero_add]
  obtain ⟨l,li,m,g,e⟩ := h.partner (x := x) (i := i) (by rw [xi];exact one_ne_zero)
    (by rw [ti];exact v)
  have p : l = j ∨ l = k := by
    by_contra! e
    exact m (by simp [x,unit,li,e.1,e.2])
  cases a : c j
  · have u : c i = true := by simpa [a] using ci
    have r : c k = true := same ▸ u
    rcases p with rfl|rfl
    · rw [tj] at g
      simp [z,a,neg_mul,div_mul_cancel₀ _ (h.reverse w)] at g
    · rw [tk,ti,h.radial w r a,h.radial v u a] at e
      simp only [r,u,↓reduceIte,neg_neg] at e
      exact NeZero.ne (2 : F) (by rw [← one_add_one_eq_two]; exact eq_neg_iff_add_eq_zero.mp e.symm)
  · have u : c i = false := by simpa [a] using ci
    have r : c k = false := same ▸ u
    have g1 : z = 1 := by simp [z,a]
    rcases p with rfl|rfl
    · rw [tj,xi,h.radial (h.reverse w) a r,h.radial (h.reverse v) a u,g1] at e
      simp only [u,a,Bool.false_eq_true,↓reduceIte,one_mul] at e
      exact neg_ne_zero.mpr (one_ne_zero : (1:F) ≠ 0) (add_left_cancel (e.trans (add_zero _).symm))
    · rw [xk,xi,g1] at e
      simp only [r,u,Bool.false_eq_true,↓reduceIte] at e
      exact NeZero.ne (2 : F) (by rw [← one_add_one_eq_two]; exact eq_neg_iff_add_eq_zero.mp e)

theorem Graph.matching (h : Graph c T) : Matching c T :=
  ⟨fun _ _ => h.reverse,fun _ _ => h.opposite,
    fun _ _ v a => h.radial v a (by simpa [a] using (h.opposite v).symm),
    fun _ _ _ => h.unique⟩

end Mettapedia.Combinatorics.WitnessRigidity.Cross
