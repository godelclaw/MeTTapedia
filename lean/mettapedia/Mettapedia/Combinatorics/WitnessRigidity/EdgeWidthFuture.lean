import Mettapedia.Combinatorics.WitnessRigidity.EdgeWidthPaths

/-!
# Sharing suffixes across all prefixes in a layered program
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgeWidth
open Matrix Finset Module
open scoped Classical

variable {K E : Type*} [Field K] {n : ℕ}

noncomputable section

open CutChain PermutationCuts

namespace Program

variable (M : Program K E n)

theorem split_step (x : Fin n → E) {k : ℕ} (h : k < n) (R : M.State (k+1) → K) :
    ∑ v, M.left x (k+1) v * R v =
    ∑ u, M.left x k u * ∑ v ∈ M.out k u, M.label k u v (x ⟨k,h⟩) * R v := by
  simp_rw [advance M x h,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  have e : M.out k u = univ.filter (· ∈ M.out k u) := by ext; simp
  conv_rhs => rw [e,sum_filter]
  exact sum_congr rfl fun v _ => by
    by_cases b : v ∈ M.out k u <;> simp [move,b,mul_assoc]

theorem future (y : Fin n → E) (k : ℕ) (h : k ≤ n) :
    ∃ R : M.State k → K, ∀ x : Fin n → E, (∀ j : Fin n, k ≤ j.val → x j = y j) →
      M.output x = ∑ u, M.left x k u * R u := by
  induction h using Nat.decreasingInduction with
  | self => exact ⟨M.read,fun _ _ => rfl⟩
  | of_succ k p ih =>
    obtain ⟨R,e⟩ := ih
    refine ⟨fun u => ∑ v ∈ M.out k u, M.label k u v (y ⟨k,p⟩) * R v,?_⟩
    intro x g
    rw [e x (fun j a => g j (by omega)),split_step M x p,g ⟨k,p⟩ le_rfl]

theorem one_step (k : ℕ) (h : k < n) :
    ∃ R : M.State (k+1) → (Fin n → E) → K, ∀ x j y,
      M.output (joinAt (front n k) x (Function.update y ⟨k,h⟩ j)) =
        ∑ u, M.left x k u * ∑ v ∈ M.out k u, M.label k u v j * R v y := by
  choose r hr using fun y => M.future y (k+1) h
  refine ⟨fun v y => r y v,?_⟩
  intro x j y
  let z := joinAt (front n k) x (Function.update y ⟨k,h⟩ j)
  have a : ∀ i : Fin n, k+1 ≤ i.val → z i = y i := by
    intro i p
    have e : i ≠ ⟨k,h⟩ := by intro b; subst i; simp at p
    simp [z,joinAt,front,show ¬i.val < k by omega,e]
  have e : z ⟨k,h⟩ = j := by simp [z,joinAt,front]
  have g : M.left z k = M.left x k := M.past fun i u => by simp [z,joinAt,front,u]
  rw [hr y z a,M.split_step z h,e,g]

end Program

end

end Mettapedia.Combinatorics.WitnessRigidity.EdgeWidth
