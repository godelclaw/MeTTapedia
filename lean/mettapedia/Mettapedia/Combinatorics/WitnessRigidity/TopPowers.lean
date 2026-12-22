import Mettapedia.Combinatorics.WitnessRigidity.TopRectangle
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi

/-!
# Independent pure powers with arbitrary affine mixing

The output vectors of the powers need not be a basis of the ambient
space. Project onto their coordinates, then count the surviving
products. In particular ternary squares give two choices per variable.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Top
open Finset MvPolynomial
variable {K I : Type*} [Field K] [Fintype I]

variable {Y : Type*} [AddCommGroup Y] [Module K Y] [Fintype K]

omit [Fintype K] in
theorem affine (c : K) (a : I → K) :
    ∃ p : MvPolynomial I K, p.totalDegree ≤ 1 ∧ ∀ x, eval x p = c + ∑ i, x i * a i := by
  refine ⟨C c + ∑ i, X i * C (a i),?_,by simp⟩
  apply (totalDegree_add _ _).trans
  refine max_le (by simp) ((totalDegree_finsetSum _ _).trans (Finset.sup_le ?_))
  intro i _
  exact (totalDegree_mul _ _).trans (by simp)

theorem powers (P : (I → K) → Y) (c : Y) (u v : I → Y) (d : I → ℕ)
    (degree : ∀ i, 2 ≤ d i) (ind : LinearIndependent K v)
    (e : ∀ x, P x = c + (∑ i, x i • u i) + ∑ i, x i ^ d i • v i) :
    (∏ i, ((Fintype.card K - 1) / d i + 1)) ≤ (Set.range P).ncard := by
  classical
  obtain ⟨r,h⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination K v)
    (LinearMap.ker_eq_bot.mpr ind.fintypeLinearCombination_injective)
  have read (x : I → K) : r (∑ i, x i ^ d i • v i) = fun i => x i ^ d i := by
    have t := LinearMap.congr_fun h (fun i => x i ^ d i)
    simpa [Fintype.linearCombination_apply] using t
  apply diagonal P (fun i y => r y i) d _ (fun i => lt_of_lt_of_le (by decide : 0 < 2) (degree i))
  intro i
  obtain ⟨p,g,b⟩ := affine (r c i) (fun j => r (u j) i)
  apply pure i p (lt_of_lt_of_le (Nat.lt_succ_of_le g) (degree i))
  intro x
  simp only [Function.comp_apply,e,map_add,read,map_sum,map_smul,Pi.add_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,b]
  exact add_comm _ _

omit [Module K Y] [Fintype K] in
theorem squares [Module (ZMod 3) Y] (P : (I → ZMod 3) → Y) (c : Y) (u v : I → Y)
    (ind : LinearIndependent (ZMod 3) v)
    (e : ∀ x, P x = c + (∑ i, x i • u i) + ∑ i, x i ^ 2 • v i) :
    2 ^ Fintype.card I ≤ (Set.range P).ncard := by
  simpa [ZMod.card] using powers P c u v (fun _ => 2) (fun _ => le_rfl) ind e

end Mettapedia.Combinatorics.WitnessRigidity.Top
