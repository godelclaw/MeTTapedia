import Mettapedia.Combinatorics.WitnessRigidity.TestTensorRank

/-!
# Restrict arbitrary masks to two independent blocks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TestTensor
open Matrix Finset EdgeRank Equiv
open scoped Classical

variable {K V Y T W X : Type*} [Field K] [Fintype V] [DecidableEq V]
  [Fintype Y] [DecidableEq Y] [Fintype T] [Fintype W] [Fintype X]
open scoped Kronecker
variable {Z : Type*} [Fintype Z] [DecidableEq Z]

variable (e : V ⊕ Y ≃ Z)
   (w : W → W → Perm V → K) (u : X → X → Perm Y → K)

def join (p : Perm V) (q : Perm Y) := e.permCongr (p.sumCongr q)

noncomputable def tensor (i j : W × X) (s : Perm Z) :=
  ∑ p, ∑ q, if join e p q = s then w i.1 j.1 p * u i.2 j.2 q else 0

omit [Fintype W] [Fintype X] in
theorem evaluate (y : Perm Z → K) (a : Perm V → K) (b : Perm Y → K)
    (h : ∀ p q, y (join e p q) = a p * b q) :
    linear (tensor e w u) y = linear w a ⊗ₖ linear u b := by
  ext ⟨i,j⟩ ⟨l,r⟩
  simp only [linear,of_apply,tensor,Finset.sum_mul,kronecker_apply]
  rw [Finset.sum_comm (s := (univ : Finset (Perm Z)))]
  refine sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine sum_congr rfl fun q _ => ?_
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,mem_univ,↓reduceIte,h]
  ring

omit [Fintype W] [Fintype X] in
theorem target :
    linear (tensor e w u) (signValue K) = linear w (signValue K) ⊗ₖ linear u (signValue K) := by
  apply evaluate
  intro p q
  simp [join,signValue,Perm.sign_permCongr,Perm.sign_sumCongr]

omit [Fintype W] [Fintype X] in
theorem restricted (A : Z → Z → K) :
    linear (tensor e w u) (product A) =
      linear w (product (fun i j => A (e (.inl i)) (e (.inl j)))) ⊗ₖ
      linear u (product (fun i j => A (e (.inr i)) (e (.inr j)))) := by
  apply evaluate
  intro p q
  unfold product
  rw [← e.prod_comp,Fintype.prod_sum_type]
  simp [join]

end Mettapedia.Combinatorics.WitnessRigidity.TestTensor
