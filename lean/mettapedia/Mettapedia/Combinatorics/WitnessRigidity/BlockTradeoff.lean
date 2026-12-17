import Mettapedia.Combinatorics.WitnessRigidity.BlockPair

/-!
# The sharp joint region for leaves, overhead and distinct inputs

An OR of AND-pairs and any additional singletons realizes the
whole feasible region. Exchanging a direct guard for a guard on
two reused selectors saves one source at a cost of one occurrence.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

open Diagram

variable {T U : BlockTree} {D E : Diagram} {a b : Bool}
variable {X : Type*} {p : X → D.Out} {q : X → E.Out}
  {W U' : Set X} {A B C : Set (X → Bool)}
  {i : D.Live} {j : E.Live}
variable {V Y : Finset (X → Bool)} {m n : ℕ}
variable {m' n' : ℕ} {s : Bool}
variable {i' j' c k r : ℕ}

def pairTree : ℕ → BlockTree
  | 0 => .fork false .leaf .leaf
  | i+1 => .fork true (pairTree i) (.fork false .leaf .leaf)

def addSingles : ℕ → BlockTree → BlockTree
  | 0, t => t
  | i+1, t => .fork true (addSingles i t) .leaf

def pairsAndSingles (i r : ℕ) := addSingles r (pairTree i)

theorem pair_size (i : ℕ) : (pairTree i).size = 2*(i+1) ∧ (pairTree i).fee true = i+1 := by
  induction i with
  | zero => decide
  | succ i ih =>
    simp [pairTree,BlockTree.size,BlockTree.fee,ih.1,ih.2]
    omega

theorem single_size (T : BlockTree) (r : ℕ) :
    (addSingles r T).size = T.size + r ∧ (addSingles r T).fee true = T.fee true := by
  induction r with
  | zero => simp [addSingles]
  | succ r ih =>
    simp [addSingles,BlockTree.size,BlockTree.fee,ih.1,ih.2]
    omega

theorem joint_size (i r : ℕ) : (pairsAndSingles i r).size = 2*(i+1)+r ∧
    (pairsAndSingles i r).extra = i+1 := by
  unfold pairsAndSingles
  rw [BlockTree.extra_eq _ true,(single_size _ _).1,(single_size _ _).2,
    (pair_size i).1,(pair_size i).2]
  omega

theorem pair_available (i k : ℕ) (le : k ≤ i) :
    Available (pairTree i) (3*(i+1)+k) (3*(i+1)-k) true := by
  induction i generalizing k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero le
    exact three_sources
  | succ i ih =>
    cases k with
    | zero => exact ((ih 0 (Nat.zero_le _)).join three_sources).increase (by omega) (by omega)
    | succ k =>
      exact ((ih k (by omega)).join two_sources).increase (by omega) (by omega)

theorem Available.singles (h : Available T n m true) (r : ℕ) :
    Available (addSingles r T) (n+r) (m+r) true := by
  induction r with
  | zero => exact h
  | succ r ih => exact ih.join single_source

theorem tradeoff (i r n m : ℕ) :
    Available (pairsAndSingles i r) n m true ↔
    3*(i+1)+r ≤ n ∧ 2*(i+1)+r+1 ≤ m ∧ 2*(3*(i+1)+r) ≤ n+m := by
  constructor
  · intro h
    obtain ⟨a,b,c⟩ := h.lower
    obtain ⟨d,e⟩ := joint_size i r
    omega
  rintro ⟨a,b,c⟩
  let k := 3*(i+1)+r-m
  have le : k ≤ i := by unfold k; omega
  exact ((pair_available i k le).singles r).increase (by unfold k; omega) (by unfold k; omega)

/-- For each block size at least two and each overhead, a single
prescribed tree realizes all the feasible pairs of budgets. -/
theorem joint_region (hc : 2 ≤ c) :
    (∃ T : BlockTree, T.size = c ∧ T.extra = k ∧ Available T n m true) ↔
    1 ≤ k ∧ 2*k ≤ c ∧ c+k ≤ n ∧ c+1 ≤ m ∧ 2*(c+k) ≤ n+m := by
  constructor
  · rintro ⟨T,rfl,rfl,h⟩
    exact ⟨(BlockTree.spectrum hc).mp ⟨T,rfl,rfl⟩ |>.1,T.bound hc,h.lower⟩
  rintro ⟨a,b,d,e,f⟩
  obtain ⟨size,price⟩ := joint_size (k-1) (c-2*k)
  refine ⟨pairsAndSingles (k-1) (c-2*k),by omega,by omega,?_⟩
  rw [tradeoff]
  omega

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
