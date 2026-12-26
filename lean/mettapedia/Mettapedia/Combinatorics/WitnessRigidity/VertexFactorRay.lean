import Mettapedia.Combinatorics.WitnessRigidity.CentralTraceDomain

/-!
# Specializing to one ordinary letter and the central letter

Map every other ordinary letter to zero, x to X and the central
letter to one. The resulting univariate polynomial retains the
coefficients of the words made of x alone.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexFactor
open Finset Matrix PrefixRank Polynomial CentralTrace
open scoped Classical

variable {E K : Type*} [Field K] {n a b s t i j : ℕ}

noncomputable section

def ray (x : E) (n : ℕ) (f : List E → K) : K[X] :=
  ∑ r ∈ range (n+1), C (f (List.replicate r x)) * X^r

def project (x : E) (f : Word (Option E) n → K) := ray x n (collect f)

theorem ray_degree (x : E) (f : List E → K) : (ray x n f).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro r hr
  apply natDegree_mul_le.trans
  rw [natDegree_C,natDegree_X_pow]
  rw [mem_range] at hr
  omega

theorem project_linear (x : E) (c : Fin a → K) (f : Fin a → Word (Option E) n → K) :
    project x (fun y => ∑ i, c i * f i y) = ∑ i, C (c i) * project x (f i) := by
  simp only [project,ray,collect_linear,map_sum,map_mul,sum_mul,Finset.mul_sum,mul_assoc]
  exact sum_comm

theorem project_cons (x : E) (f : Word (Option E) (n+1) → K) :
    project x f = project x (f ∘ PrefixRank.cons none) +
      X * project x (f ∘ PrefixRank.cons (some x)) := by
  unfold project ray
  have z : collect (f ∘ PrefixRank.cons none) (List.replicate (n+1) x) = 0 :=
    collect_long _ _ (by simp)
  have e : (∑ r ∈ range (n+1), C (collect (f ∘ PrefixRank.cons none)
      (List.replicate r x)) * X^r) =
      ∑ r ∈ range (n+1+1), C (collect (f ∘ PrefixRank.cons none)
        (List.replicate r x)) * X^r := by
    conv_rhs => rw [sum_range_succ,z]
    simp
  rw [e,sum_range_succ',sum_range_succ' (fun r => C (collect (f ∘ PrefixRank.cons none)
    (List.replicate r x)) * X^r)]
  simp only [List.replicate_succ,List.replicate_zero,collect,add_zero,Finset.mul_sum]
  rw [add_right_comm,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro r _
  rw [map_add,pow_succ]
  ring

def edge (x : E) (M : Option E → Matrix (Fin a) (Fin b) K) (i : Fin a) (j : Fin b) :
    K[X] := C (M none i j) + X * C (M (some x) i j)

theorem edge_degree (x : E) (M : Option E → Matrix (Fin a) (Fin b) K)
    (i : Fin a) (j : Fin b) : (edge x M i j).natDegree ≤ 1 := by
  unfold edge
  apply (natDegree_add_le _ _).trans
  rw [max_le_iff,natDegree_C]
  exact ⟨by decide,natDegree_mul_le.trans (by simp)⟩

theorem project_step (x : E) {f : Fin a → Word (Option E) (n+1) → K}
    {g : Fin b → Word (Option E) n → K}
    (M : Option E → Matrix (Fin a) (Fin b) K)
    (eq : ∀ i u v, f i (PrefixRank.cons u v) = ∑ j, M u i j * g j v)
    (i : Fin a) :
    project x (f i) = ∑ j, edge x M i j * project x (g j) := by
  have h (z) : (f i ∘ PrefixRank.cons z) = fun v => ∑ j, M z i j * g j v :=
    funext (eq i z)
  rw [project_cons,h,h,project_linear,project_linear]
  simp only [edge,add_mul,mul_assoc,Finset.mul_sum,sum_add_distrib]

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexFactor
