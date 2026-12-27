import Mettapedia.Combinatorics.WitnessRigidity.ReachableRowsOutputs

/-!
# A rank-one change of parameters exposes a reachable direction

A column direction outside the constant space has a separating kernel
vector. Changing parameters preserves its blindness to constant rows.
The changed vector gives a witness for the row direction.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ReachableRows
open Finset Matrix MvPolynomial PrimitiveRows WideMinors TightWeights
open scoped Classical

variable {r : ℕ} {σ K I J : Type*}

variable [Field K] [Fintype J] {A B : Table r J (Poly σ K)}
  {s : Finset (Fin r)} {u : Fin r → K} {y : J → Poly σ K}

noncomputable def scatter [Fintype I] (c : I → J) (z : I → Poly σ K) (j : J) :=
  ∑ i, if c i = j then z i else 0

theorem scatter_eval [Fintype I] (c : I → J) (z : I → Poly σ K) (v : J → Poly σ K) :
    v ⬝ᵥ scatter c z = (v ∘ c) ⬝ᵥ z := by
  simp only [dotProduct,scatter,Finset.mul_sum,mul_ite,mul_zero,Function.comp_apply]
  rw [sum_comm]
  simp

theorem witness {v : J → K} (out : v ∉ constants A) :
    ∃ y : J → Poly σ K, Blind A y ∧ (∀ i, A i ⬝ᵥ y = 0) ∧ (C ∘ v) ⬝ᵥ y ≠ 0 := by
  change ¬∀ c : Fin (r+1) → J, ((C ∘ v) ∘ c) ⬝ᵥ cof (A.submatrix id c) = 0 at out
  obtain ⟨c,hc⟩ := not_forall.mp out
  refine ⟨scatter c (cof (A.submatrix id c)), fun w mem => ?_,fun i => ?_,?_⟩
  · rw [scatter_eval]
    exact (show Member A (C ∘ w) from mem) c
  · rw [scatter_eval]
    exact reflexive A i c
  · rwa [scatter_eval]

theorem map_test (f : Poly σ K →+* Poly σ K) (z : J → Poly σ K) :
    (f ∘ z) ⬝ᵥ (f ∘ y) = f (z ⬝ᵥ y) := by
  simp only [dotProduct,map_sum,map_mul,Function.comp_apply]

theorem fixed_test (f : Poly σ K →+* Poly σ K) (fixed : ∀ c, f (C c) = C c)
    (w : J → K) : (C ∘ w) ⬝ᵥ (f ∘ y) = f ((C ∘ w) ⬝ᵥ y) := by
  simp only [dotProduct,map_sum,map_mul,Function.comp_apply,fixed]

theorem displacement {v : J → K} (out : v ∉ constants A)
    (f : Poly σ K →+* Poly σ K) (inj : Function.Injective f) (fixed : ∀ c, f (C c) = C c)
    (b : Poly σ K) {d : Poly σ K} (hd : d ≠ 0)
    (change : ∀ i, A i = b • (A.map f) i + (d * C (u i)) • (C ∘ v : J → Poly σ K)) :
    u ∈ outputs A := by
  obtain ⟨z,blind,zero,live⟩ := witness out
  have ne := inj.ne (show (C ∘ v) ⬝ᵥ z ≠ 0 from live)
  rw [map_zero] at ne
  refine ⟨d * f ((C ∘ v) ⬝ᵥ z), f ∘ z, mul_ne_zero hd ne,fun w hw => ?_,fun i => ?_⟩
  · rw [fixed_test f fixed,blind w hw,map_zero]
  have base : (A.map f) i ⬝ᵥ (f ∘ z) = 0 := by
    change (f ∘ A i) ⬝ᵥ (f ∘ z) = 0
    rw [map_test,zero,map_zero]
  rw [change i,add_dotProduct,smul_dotProduct,base,smul_zero,zero_add,smul_dotProduct,
    fixed_test f fixed,smul_eq_mul,mul_right_comm]

end Mettapedia.Combinatorics.WitnessRigidity.ReachableRows
