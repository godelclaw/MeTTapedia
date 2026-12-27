import Mettapedia.Combinatorics.WitnessRigidity.TightWeightsExchange

/-!
# Constant directions reachable while all fixed rows read zero

A common polynomial scale keeps the witnesses in the original ring.
Restriction to the unreplaced coordinates of any frame is injective.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ReachableRows
open Finset Matrix MvPolynomial PrimitiveRows WideMinors TightWeights
open scoped Classical

variable {r : ℕ} {σ K I J : Type*}

variable [Field K] [Fintype J] {A B : Table r J (Poly σ K)}
  {s : Finset (Fin r)} {u : Fin r → K} {y : J → Poly σ K}

def outputs (A : Table r J (Poly σ K)) : Submodule K (Fin r → K) where
  carrier := {u | ∃ d : Poly σ K, ∃ y, d ≠ 0 ∧ Blind A y ∧
    ∀ i, A i ⬝ᵥ y = d * C (u i)}
  zero_mem' := by
    refine ⟨1,0,one_ne_zero,fun v _ => ?_,fun i => ?_⟩ <;> simp
  add_mem' := by
    rintro u v ⟨d,y,hd,hy,ey⟩ ⟨e,z,he,hz,ez⟩
    refine ⟨d*e,e • y + d • z,mul_ne_zero hd he,fun w hw => ?_,fun i => ?_⟩
    · rw [dotProduct_add,dotProduct_smul,dotProduct_smul,hy w hw,hz w hw]
      simp
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,ey,ez,Pi.add_apply,map_add,mul_add,
      smul_eq_mul,smul_eq_mul,mul_left_comm e,mul_assoc,mul_assoc]
  smul_mem' := by
    rintro c u ⟨d,y,hd,hy,ey⟩
    refine ⟨d,(C c : Poly σ K) • y,hd,fun w hw => ?_,fun i => ?_⟩
    · rw [dotProduct_smul,hy w hw,smul_zero]
    rw [dotProduct_smul,ey,Pi.smul_apply,smul_eq_mul,smul_eq_mul,map_mul,mul_left_comm]

theorem column {v : J → Poly σ K} (big : Large B) (mem : Member B v)
    (quiet : ∀ i, B i ⬝ᵥ y = 0) : v ⬝ᵥ y = 0 := by
  obtain ⟨c,hc⟩ := big
  have eq := congrArg (fun w => w ⬝ᵥ y) (mem.expand c)
  simp only [sum_dotProduct,smul_dotProduct,quiet,smul_eq_mul,mul_zero,sum_const_zero] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left hc

theorem detect (big : Large A) (f : Frame A s B) (mem : u ∈ outputs A)
    (zero : ∀ i ∉ s, u i = 0) : u = 0 := by
  obtain ⟨d,y,hd,blind,eq⟩ := mem
  have quiet (i : Fin r) : B i ⬝ᵥ y = 0 := by
    by_cases hi : i ∈ s
    · exact blind.fixed f hi
    rw [f.keep i hi,eq,zero i hi,map_zero,mul_zero]
  funext i
  have e := column f.full ((f.sub.same big f.full).mp (reflexive A i)) quiet
  rw [eq,mul_eq_zero] at e
  exact C_injective σ K (by rw [e.resolve_left hd,Pi.zero_apply,map_zero])

theorem restrict_injective (big : Large A) (f : Frame A s B) {v : Fin r → K}
    (hu : u ∈ outputs A) (hv : v ∈ outputs A) (same : ∀ i ∉ s, u i = v i) : u = v :=
  sub_eq_zero.mp (detect big f ((outputs A).sub_mem hu hv)
    (fun i hi => sub_eq_zero.mpr (same i hi)))

end Mettapedia.Combinatorics.WitnessRigidity.ReachableRows
