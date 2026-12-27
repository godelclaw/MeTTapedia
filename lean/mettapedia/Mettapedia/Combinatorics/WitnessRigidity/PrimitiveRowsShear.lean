import Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRowsExchange

/-!
# Changing many rows along one common direction

When every change by that direction alone is invisible to the
determinant, simultaneous changes are invisible as well.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRows
open Finset Matrix MvPolynomial
open scoped Classical

variable {r : ℕ} {σ K R S : Type*}

variable {I : Type*} [DecidableEq I] [Fintype I] [CommRing R]

theorem unchanged (A B : Matrix I I R) (v : I → R) (s : Finset I)
    (out : ∀ i ∉ s, A i = B i) (move : ∀ i ∈ s, ∃ c : R, B i = A i + c • v)
    (stop : ∀ i ∈ s, (A.updateRow i v).det = 0) : B.det = A.det := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    have eq : A = B := Matrix.ext fun i j => congrFun (out i (notMem_empty _)) j
    rw [eq]
  | @insert i s hi ih =>
    obtain ⟨c,hc⟩ := move i (mem_insert_self _ _)
    let T := A.updateRow i (B i)
    have first : T.det = A.det := by
      unfold T
      rw [hc, det_updateRow_add, updateRow_eq_self, det_updateRow_smul,
        stop i (mem_insert_self _ _), mul_zero, add_zero]
    refine Eq.trans (ih T ?_ ?_ ?_) first
    · intro j hj
      by_cases ji : j = i
      · subst j; exact updateRow_self
      · rw [show T j = A j from updateRow_ne ji]
        exact out j (by simp [ji,hj])
    · intro j hj
      have ne : j ≠ i := fun e => hi (e ▸ hj)
      rw [show T j = A j from updateRow_ne ne]
      exact move j (mem_insert_of_mem hj)
    · intro j hj
      have ne : i ≠ j := fun e => hi (e.symm ▸ hj)
      unfold T
      rw [updateRow_comm A ne, hc, det_updateRow_add, det_updateRow_smul,
        ← updateRow_ne (M := A) (b := v) ne, updateRow_eq_self,
        stop j (mem_insert_of_mem hj)]
      have z : ((A.updateRow j v).updateRow i v).det = 0 := by
        apply det_zero_of_row_eq ne
        rw [updateRow_self, updateRow_ne ne.symm, updateRow_self]
      rw [z,mul_zero,add_zero]

omit [CommRing R] in
theorem border_update (A : ArrayM r R) (x v : Row r R) (i : Fin r) :
    (border A x).updateRow i.succ v = border (A.updateRow i v) x := by
  ext j z
  cases j using Fin.cases <;> simp [Matrix.updateRow_apply, Ne.symm i.succ_ne_zero]

/-- Row changes along the test row preserve the bordered determinant. -/
theorem along_test {A B : ArrayM r R} (v : Row r R)
    (move : ∀ i, ∃ c : R, B i = A i + c • v) :
    (border B v).det = (border A v).det := by
  apply unchanged _ _ v (univ.erase 0)
  · intro j hj
    have e : j = 0 := by simpa using hj
    rw [e, border_zero, border_zero]
  · intro j hj
    cases j using Fin.cases with
    | zero => exact (notMem_erase _ _ hj).elim
    | succ i => simpa only [border_succ] using move i
  · intro j hj
    have ne := (mem_erase.mp hj).1
    have e := det_updateRow_eq_zero (M := border A v) ne.symm
    rwa [border_zero] at e

theorem along_blocked {A B : ArrayM r R} (v : Row r R) (s : Finset (Fin r))
    (out : ∀ i ∉ s, A i = B i) (move : ∀ i, ∃ c : R, B i = A i + c • v)
    (stop : ∀ i ∈ s, ¬Full (A.updateRow i v)) (x : Row r R) :
    (border B x).det = (border A x).det := by
  apply unchanged _ _ v (s.image Fin.succ)
  · intro j hj
    cases j using Fin.cases with
    | zero => rfl
    | succ i =>
      have no : i ∉ s := fun m => hj (mem_image_of_mem _ m)
      rw [border_succ,border_succ,out i no]
  · intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    rw [border_succ, border_succ]
    exact move i
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [border_update]
    by_contra ne
    exact stop i hi (full_of_border _ ne)

end Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRows
