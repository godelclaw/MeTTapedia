import Mettapedia.Combinatorics.WitnessRigidity.BlockOptimum

/-!
# The range of optimal occurrence counts

Every overhead between one and half the block size occurs.
One opposite-colored pair creates one unit of overhead.
Extra singleton leaves can be attached without changing it.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

open Diagram

variable {T U : BlockTree} {D E : Diagram} {a b : Bool}

def paired : ℕ → BlockTree
  | 0 => .fork false .leaf .leaf
  | n+1 => .fork true (.fork false .leaf .leaf) (paired n)

def pad : ℕ → BlockTree → BlockTree
  | 0, t => t
  | n+1, t => .fork true .leaf (pad n t)

theorem paired_shape (n : ℕ) :
    (paired n).size = 2*(n+1) ∧ (paired n).fee true = n+1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp [paired,BlockTree.size,BlockTree.fee,ih.1,ih.2]
    omega

theorem pad_shape (n : ℕ) (T : BlockTree) :
    (pad n T).size = n + T.size ∧ (pad n T).fee true = T.fee true := by
  induction n with
  | zero => simp [pad]
  | succ n ih =>
    simp [pad,BlockTree.size,BlockTree.fee,ih.1,ih.2]
    omega

theorem BlockTree.spectrum {c k : ℕ} (p : 2 ≤ c) :
    (∃ T : BlockTree, T.size = c ∧ T.extra = k) ↔ 1 ≤ k ∧ 2*k ≤ c := by
  constructor
  · rintro ⟨T,rfl,rfl⟩
    exact ⟨by rw [extra_eq T true]; omega,T.bound p⟩
  rintro ⟨l,r⟩
  let T := pad (c - 2*k) (paired (k-1))
  have g : T.size = c ∧ T.fee true = k := by
    unfold T
    rw [(pad_shape _ _).1,(pad_shape _ _).2,(paired_shape _).1,(paired_shape _).2]
    omega
  exact ⟨T,g.1,by rw [extra_eq T true]; omega⟩

/-- The smallest mixed tree has three block and four outside leaves. -/
theorem mixed_three :
    let T := BlockTree.fork true (.fork false .leaf .leaf) .leaf
    ¬ T.uniform true ∧ ¬ T.uniform false ∧
    IsLeast {n | ∃ D, Induces D T ∧ D.count univ = 2^D.c+1 ∧ D.n = n} 4 := by
  intro T
  exact ⟨by simp [T,BlockTree.uniform],by simp [T,BlockTree.uniform],T.optimum⟩

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
