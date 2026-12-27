import Mettapedia.Combinatorics.WitnessRigidity.TestTensorCombine

/-!
# Any number of blocks and arbitrary global masks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TestTensor
open Matrix Finset EdgeRank Equiv
open scoped Classical

variable {K V Y T W X : Type*} [Field K] [Fintype V] [DecidableEq V]
  [Fintype Y] [DecidableEq Y] [Fintype T] [Fintype W] [Fintype X]
open scoped Kronecker
variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- A square linear test using n letters with target rank at least a and
rank at most b on every edge product. -/
def Has (K : Type*) [Field K] (n a b : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (w : I → I → Perm (Fin n) → K),
    a ≤ (linear w (signValue K)).rank ∧
    ∀ A : Fin n → Fin n → K, (linear w (product A)).rank ≤ b

variable {n m a b c d : ℕ}

theorem Has.lower (test : Has K n a b) (p : Border T (signValue K (Y := Fin n))) :
    a ≤ Fintype.card T * b := by
  obtain ⟨_,_,w,s,h⟩ := test
  exact s.trans (p.linear_bound w h)

theorem Has.add (h : Has K n a b) (k : Has K m c d) : Has K (n+m) (a*c) (b*d) := by
  obtain ⟨I,_,w,s,r⟩ := h
  obtain ⟨J,_,u,t,q⟩ := k
  refine ⟨I × J,inferInstance,tensor finSumFinEquiv w u,?_,?_⟩
  · rw [target,multiplicative]
    exact Nat.mul_le_mul s t
  intro A
  rw [restricted,multiplicative]
  exact Nat.mul_le_mul (r _) (q _)

theorem idle (K : Type*) [Field K] (n : ℕ) : Has K n 1 1 := by
  let w : Unit → Unit → Perm (Fin n) → K := fun _ _ p => if p = Equiv.refl _ then 1 else 0
  have eq : linear w (signValue K) = 1 := by
    ext i j
    simp [w,linear,ite_mul,signValue]
  exact ⟨_,inferInstance,w,by rw [eq,rank_one,Fintype.card_unit],fun _ =>
    (rank_le_card_width _).trans_eq Fintype.card_unit⟩

theorem Has.repeat (h : Has K n a b) (s : ℕ) : Has K (n*s) (a^s) (b^s) := by
  induction s with
  | zero => simpa using idle K 0
  | succ s ih =>
    rw [Nat.mul_succ,pow_succ,pow_succ]
    exact ih.add h

theorem Has.pad (h : Has K n a b) (le : n ≤ m) : Has K m a b := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le le
  simpa using h.add (idle K i)

theorem Has.power_bound (h : Has K n a b) (s : ℕ) (le : n*s ≤ m)
    (p : Border T (signValue K (Y := Fin m))) :
    a^s ≤ Fintype.card T * b^s :=
  ((h.repeat s).pad le).lower p

end Mettapedia.Combinatorics.WitnessRigidity.TestTensor
