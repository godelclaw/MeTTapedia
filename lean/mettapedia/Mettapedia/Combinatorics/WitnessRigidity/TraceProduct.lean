import Mettapedia.Combinatorics.WitnessRigidity.LocusChord

/-!
# Degree calculus for ternary fibre sums
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Trace
open scoped Classical
open Finset Module Locus
variable {I X J K : Type*} [Field K] [Fintype I] [DecidableEq I]

variable {p : X → I → K} {b : I → ℕ} {d e : ℕ} {f u : X → K}

theorem powers (g : Grid p b) (h : f ∈ space p b d) (i : I) (n : ℕ) :
    (fun x => f x * p x i ^ n) ∈ space p b (d+n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simp only [pow_succ,← mul_assoc,← Nat.add_assoc]
    exact g.coordinate i ih

theorem monomials (g : Grid p b) (h : f ∈ space p b d) (a : Index b) (s : Finset I) :
    (fun x => f x * ∏ i ∈ s, p x i ^ (a i).val) ∈ space p b (d + ∑ i ∈ s, (a i).val) := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert i s n ih =>
    simp only [prod_insert n,sum_insert n]
    rw [add_comm (a i).val,← add_assoc]
    simpa only [mul_assoc,mul_comm (p _ i ^ _)] using powers g ih i (a i).val

theorem mul (g : Grid p b) (h : f ∈ space p b d) (a : u ∈ space p b e) :
    (fun x => f x * u x) ∈ space p b (d+e) := by
  induction a using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨t,r,rfl⟩ := mem_image.mp hu
    exact mono p b (Nat.add_le_add_left (mem_filter.mp r).2 _) (monomials g h t univ)
  | zero => simp only [Pi.zero_apply,mul_zero]; exact Submodule.zero_mem _
  | add u v _ _ a c =>
    simp only [Pi.add_apply,mul_add]
    exact Submodule.add_mem _ a c
  | smul c u _ a =>
    simpa only [Pi.smul_apply,smul_eq_mul,mul_left_comm (f _) c] using!
      (space p b (d+e)).smul_mem c a

theorem product (g : Grid p b) (v : J → X → K) (n : J → ℕ)
    (a : ∀ j, v j ∈ space p b (n j)) (s : Finset J) :
    (fun x => ∏ j ∈ s, v j x) ∈ space p b (∑ j ∈ s, n j) := by
  induction s using Finset.induction_on with
  | empty => simpa using one p b
  | @insert j s z ih =>
    simp only [prod_insert z,sum_insert z]
    exact mul g (a j) ih

end Mettapedia.Combinatorics.WitnessRigidity.Trace
