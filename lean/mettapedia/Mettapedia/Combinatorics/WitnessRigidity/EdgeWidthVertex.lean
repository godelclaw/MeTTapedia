import Mettapedia.Combinatorics.WitnessRigidity.EdgeWidthFuture
import Mettapedia.Combinatorics.WitnessRigidity.PermutationCutsFront

/-!
# From a minimum total number of vertices to equality at each layer
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgeWidth
open Matrix Finset Module
open scoped Classical

variable {K E : Type*} [Field K] {n : ℕ}

noncomputable section

open CutChain PermutationCuts

namespace Program

variable {M : Program K (Fin n) n}

theorem cut_le (M : Program K (Fin n) n) {k : ℕ} (h : k ≤ n) :
    CutChain.width M.output (front n k) ≤ M.size k := by
  choose r hr using fun y => M.future y k h
  let L : Matrix (Fin n → Fin n) (M.State k) K := Matrix.of fun x => M.left x k
  let R : Matrix (M.State k) (Fin n → Fin n) K := Matrix.of fun u y => r y u
  have g : flatten M.output (front n k) = L * R := by
    ext x y
    let z := joinAt (front n k) x y
    have e : M.left z k = M.left x k := M.past fun i u => by simp [z,joinAt,front,u]
    have a : ∀ i : Fin n, k ≤ i.val → z i = y i :=
      fun i u => by simp [z,joinAt,front,not_lt.mpr u]
    rw [flatten,of_apply,hr y z a,e]
    rfl
  rw [CutChain.width,g]
  exact (rank_mul_le_left _ _).trans L.rank_le_card_width

theorem states (h : Supported M.output) {k : ℕ} (a : k ≤ n) :
    n.choose k ≤ M.size k := by
  have d := (minor h (front n k)).trans (M.cut_le a)
  rwa [front_card a,Fintype.card_fin] at d

theorem vertex_floor (h : Supported M.output) : 2^n ≤ M.vertices := by
  rw [← Nat.sum_range_choose,vertices]
  exact sum_le_sum fun _ hu => states h (Nat.le_of_lt_succ (mem_range.mp hu))

theorem tight (h : Supported M.output) (e : M.vertices = 2^n) {k : ℕ} (a : k ≤ n) :
    M.size k = n.choose k := by
  by_contra v
  have p := sum_lt_sum (s := range (n+1)) (f := n.choose) (g := M.size)
    (fun _ hu => states h (Nat.le_of_lt_succ (mem_range.mp hu)))
    ⟨k,mem_range.mpr (by omega),lt_of_le_of_ne (states h a) (Ne.symm v)⟩
  rw [Nat.sum_range_choose] at p
  exact (ne_of_lt p) e.symm

end Program

end

end Mettapedia.Combinatorics.WitnessRigidity.EdgeWidth
