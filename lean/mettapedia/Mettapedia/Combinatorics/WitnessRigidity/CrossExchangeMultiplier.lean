import Mettapedia.Combinatorics.WitnessRigidity.CrossExchangeLift

/-!
# A diagonal action on reachable outputs

Whenever no feasible exchange crosses between labels, multiplication
by the label vector preserves the entire reachable subspace.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CrossExchange
open Finset Matrix MvPolynomial PrimitiveRows WideMinors ReachableRows TightWeights
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable [Field K] [Fintype J] {A B : Table r J (Poly σ K)}
  {s : Finset (Fin r)} {j : Fin r → J} {y : J → Poly σ K}

def Compatible (A B : Table r J (Poly σ K)) (s : Finset (Fin r)) (u : Fin r → K) :=
  ∀ i ∈ s, ∀ k ∉ s, Large (B.updateRow k (A i)) → u k = u i

theorem expand {i : Fin r} (mem : Member B (A i)) (j : Fin r → J) (z : J → Poly σ K) :
    minors B j * (A i ⬝ᵥ z) =
      ∑ k, minors (B.updateRow k (A i)) j * (B k ⬝ᵥ z) := by
  have eq := congrArg (fun w => w ⬝ᵥ z) (mem.expand j)
  simp only [sum_dotProduct,smul_dotProduct,smul_eq_mul] at eq
  exact eq.symm

variable {u : Fin r → K} {z : J → Poly σ K}

theorem extend (big : Large A) (f : Frame A s B) (h : Blind A y)
    (hj : minors B j ≠ 0) (ok : Compatible A B s u)
    (eq : ∀ k, B k ⬝ᵥ z = minors B j * (C (u k) * (B k ⬝ᵥ y))) (i : Fin r) :
    A i ⬝ᵥ z = minors B j * (C (u i) * (A i ⬝ᵥ y)) := by
  by_cases hi : i ∈ s
  · have mem := (f.sub.same big f.full).mp (WideMinors.reflexive A i)
    apply mul_left_cancel₀ hj
    rw [expand mem j z, ← mul_assoc (minors B j) (C (u i)),mul_left_comm,
      expand mem j y,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [eq]
    by_cases hk : k ∈ s
    · simp [h.fixed f hk]
    by_cases ne : minors (B.updateRow k (A i)) j = 0
    · simp [ne]
    rw [ok i hi k hk ⟨j,ne⟩]
    ac_rfl
  simpa only [f.keep i hi] using eq i

theorem multiply (big : Large A) (f : Frame A s B) (sat : Closed A s B)
    (ok : Compatible A B s u) {v : Fin r → K} (mem : v ∈ outputs A) :
    u * v ∈ outputs A := by
  obtain ⟨d,y,hd,h,eval⟩ := mem
  obtain ⟨j,hj⟩ := f.full
  obtain ⟨z,hz,eq⟩ := lift big f sat h j u
  refine ⟨minors B j * d,z,mul_ne_zero hj hd,hz,fun i => ?_⟩
  rw [extend big f h hj ok eq,eval,Pi.mul_apply,map_mul]
  ac_rfl

theorem crossing (big : Large A) (f : Frame A s B) (sat : Closed A s B)
    (root : 1 ∈ outputs A) (out : u ∉ outputs A) :
    ∃ i ∈ s, ∃ k ∉ s, u k ≠ u i ∧ Large (B.updateRow k (A i)) := by
  by_contra! no
  have ok : Compatible A B s u := fun i hi k hk large => by
    by_contra ne
    exact no i hi k hk ne large
  exact out (by simpa using multiply big f sat ok root)

end Mettapedia.Combinatorics.WitnessRigidity.CrossExchange
