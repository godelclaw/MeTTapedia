import Mettapedia.Combinatorics.WitnessRigidity.SubsetTestSign

/-!
# Expansion of a determinant in a block of columns
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SubsetTest
open Matrix Finset EdgeRank Equiv
open scoped Classical

variable {K V : Type*} [Field K] [Fintype V] [DecidableEq V] {t d : ℕ}
open Sum
variable (e : Frame V t d)

def stack (F G : Fin t → V → K) (D : Fin d → V → K) : Matrix V V K :=
  of (fun i j => Sum.elim (Sum.elim F G) D (e.symm j) i)

variable (F G : Fin t → V → K) (D : Fin d → V → K)

omit [Field K] [Fintype V] [DecidableEq V] in
@[simp] theorem left (i : Fin t) (v : V) :
    stack e F G D v (e (inl (inl i))) = F i v := by simp [stack]

omit [Field K] [Fintype V] [DecidableEq V] in
@[simp] theorem right (i : Fin t) (v : V) :
    stack e F G D v (e (inl (inr i))) = G i v := by simp [stack]

omit [Field K] [Fintype V] [DecidableEq V] in
@[simp] theorem last (i : Fin d) (v : V) :
    stack e F G D v (e (inr i)) = D i v := by simp [stack]

omit [DecidableEq V] in
theorem blocks (f : V → K) :
    (∏ i, f i) =
      (∏ i, f (e (inl (inl i)))) * (∏ i, f (e (inl (inr i)))) * ∏ i, f (e (inr i)) := by
  rw [← e.prod_comp f,Fintype.prod_sum_type,Fintype.prod_sum_type]

theorem volume :
    (stack e F G D).det = ∑ p : Perm V, signValue K p *
      ((∏ i, F i (p (e (inl (inl i))))) * (∏ i, G i (p (e (inl (inr i))))) *
        ∏ i, D i (p (e (inr i)))) := by
  rw [det_apply']
  refine sum_congr rfl fun p _ => ?_
  rw [blocks e]
  simp [signValue]

def takeCols (B : Matrix V V K) (v : Fin t → V) (i : Fin t) (x : V) := B x (v i)

theorem expand (B : Matrix V V K) (a : Fin t → V → K)
    (h : ∀ i x, F i x = ∑ j, a i j * B x j) :
    (stack e F G D).det =
      ∑ v : Fin t → V, (∏ i, a i (v i)) * (stack e (takeCols B v) G D).det := by
  simp only [volume,h,Finset.mul_sum]
  rw [Finset.sum_comm (s := (univ : Finset (Fin t → V)))]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.prod_sum (κ := fun _ : Fin t => V)
    (fun i j => a i j * B (p (e (inl (inl i)))) j)]
  rw [Finset.sum_mul,Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [Finset.prod_mul_distrib]
  unfold takeCols
  ring

theorem coordinates (B : Matrix V V K) (h : B.det ≠ 0) :
    ∃ a : Fin t → V → K, ∀ i x, F i x = ∑ j, a i j * B x j := by
  refine ⟨fun i => B⁻¹ *ᵥ F i,fun i x => ?_⟩
  have eq : B *ᵥ (B⁻¹ *ᵥ F i) = F i := by
    rw [mulVec_mulVec,mul_nonsing_inv B (isUnit_iff_ne_zero.mpr h),one_mulVec]
  exact ((congrFun eq x).symm.trans (sum_congr rfl fun j _ => mul_comm _ _))

end Mettapedia.Combinatorics.WitnessRigidity.SubsetTest
