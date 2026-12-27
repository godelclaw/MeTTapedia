import Mettapedia.Combinatorics.WitnessRigidity.SubsetABPOutput

/-!
# Relabelling and masking letters at each position preserve the graph
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SubsetABP
open Finset EdgeWidth CutChain PermutationCuts
open scoped Classical

variable {K : Type*} [Field K] {n : ℕ}

noncomputable section

variable {E J : Type*}

def relabel (M : Program K E n) (f : ℕ → J → E) (g : ℕ → J → K) : Program K J n where
  State := M.State
  finite := M.finite
  out := M.out
  start := M.start
  read := M.read
  label k u v j := M.label k u v (f k j) * g k j

variable (M : Program K E n) (f : ℕ → J → E) (g : ℕ → J → K)

theorem action (k : ℕ) (u : M.State k) (v : M.State (k+1)) (j : J) :
    (relabel M f g).move k u v j = M.move k u v (f k j) * g k j := by
  unfold Program.move
  by_cases a : v ∈ M.out k u
  · rw [ite_eq_left a]
    exact ite_eq_left a
  rw [ite_eq_right a,zero_mul]
  exact ite_eq_right a

theorem scaled (x : Fin n → J) {k : ℕ} (a : k ≤ n) (s : M.State k) :
    (relabel M f g).left x k s =
      M.left (fun j => f j.val (x j)) k s * ∏ i ∈ front n k, g i.val (x i) := by
  induction k with
  | zero => rw [begin_empty,prod_empty,mul_one]; rfl
  | succ k ih =>
    have h : k < n := a
    rw [Program.advance (relabel M f g) x h s,M.advance _ h s,step h,
        prod_insert (by simp [front]),sum_mul]
    apply sum_congr rfl
    intro u _
    rw [ih h.le u,action M f g k u s]
    ac_rfl

theorem relabel_output (x : Fin n → J) :
    (relabel M f g).output x =
      M.output (fun j => f j.val (x j)) * ∏ i, g i.val (x i) := by
  rw [Program.output,Program.output,sum_mul]
  apply sum_congr rfl
  intro u _
  rw [scaled M f g x le_rfl u,complete]
  exact mul_right_comm _ _ _

end

end Mettapedia.Combinatorics.WitnessRigidity.SubsetABP
