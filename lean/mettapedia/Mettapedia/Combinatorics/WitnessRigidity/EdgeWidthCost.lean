import Mettapedia.Combinatorics.WitnessRigidity.EdgeWidthVertex

/-!
# Transition count of every vertex-minimal permutation program
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgeWidth
open Matrix Finset Module
open scoped Classical

variable {K E : Type*} [Field K] {n : ℕ}

noncomputable section

open CutChain PermutationCuts

namespace Program

variable {M : Program K (Fin n) n}

theorem at_least (h : Supported M.output) (e : M.vertices = 2^n)
    {k : ℕ} (a : k < n) (u : M.State k) : n-k ≤ (M.out k u).card := by
  obtain ⟨R,g⟩ := M.one_step k a
  have p : Scan M.output (front n k) ⟨k,a⟩ (fun x => M.left x k) (M.label k) R (M.out k) := g
  have i : (⟨k,a⟩ : Fin n) ∉ front n k := by simp [front]
  have v : Fintype.card (M.State k) = (Fintype.card (Fin n)).choose (front n k).card := by
    rw [Fintype.card_fin,front_card a.le]
    exact tight h e a.le
  simpa only [Fintype.card_fin,front_card a.le] using degree p h i v u

theorem edges_floor (h : Supported M.output) (e : M.vertices = 2^n)
    {k : ℕ} (a : k < n) : n.choose k * (n-k) ≤ M.edges k := by
  have t := sum_le_sum (s := univ) (fun u _ => at_least h e a u)
  rw [sum_const,card_univ,smul_eq_mul] at t
  rw [← tight h e a.le]
  exact t

theorem aggregate (n : ℕ) :
    (∑ k ∈ range n, n.choose k * (n-k)) = n * 2^(n-1) := by
  cases n with
  | zero => simp
  | succ n =>
    simp_rw [← Nat.choose_succ_right_eq,← Nat.add_one_mul_choose_eq]
    rw [← mul_sum,Nat.sum_range_choose,Nat.add_sub_cancel]

theorem cost_floor (h : Supported M.output) (e : M.vertices = 2^n) :
    n * 2^(n-1) ≤ M.cost := by
  rw [← aggregate,cost]
  exact sum_le_sum fun _ hu => edges_floor h e (mem_range.mp hu)

end Program

end

end Mettapedia.Combinatorics.WitnessRigidity.EdgeWidth
