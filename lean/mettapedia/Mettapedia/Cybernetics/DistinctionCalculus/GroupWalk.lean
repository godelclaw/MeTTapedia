import Mettapedia.Cybernetics.DistinctionCalculus.MetricApproximation

/-!
# Short certificates for metric approximation

A walk records the original pair costs and the number of edges separately.
Cycles can be erased without increasing either quantity. This gives one
length bound for every nonnegative surcharge per edge.
-/

namespace Mettapedia.Cybernetics.DistinctionCalculus
open Mettapedia.Combinatorics.WitnessRigidity.Contingent
open Finset
variable {V : Type*} [DecidableEq V]

inductive GroupWalk (g : Dissimilarity V) : V → V → ℕ → ℚ → Prop where
  | nil (x : V) : GroupWalk g x x 0 0
  | cons {x y : V} {n : ℕ} {c : ℚ} (u : V) (w : GroupWalk g x y n c) :
      GroupWalk g u y (n+1) (g.edge u x + c)

namespace GroupWalk
variable {g : Dissimilarity V} {x y z : V} {n m : ℕ} {c d : ℚ}

theorem one (g : Dissimilarity V) (x y : V) : GroupWalk g x y 1 (g.edge x y) := by
  simpa using cons x (nil (g := g) y)

theorem append (p : GroupWalk g x y n c) (q : GroupWalk g y z m d) :
    GroupWalk g x z (n+m) (c+d) := by
  induction p with
  | nil => simpa
  | cons u _ ih => simpa [Nat.succ_add,add_assoc] using cons u (ih q)

inductive Simple (g : Dissimilarity V) : V → V → ℕ → ℚ → Finset V → Prop where
  | nil (x : V) : Simple g x x 0 0 {x}
  | cons {x y : V} {n : ℕ} {c : ℚ} {s : Finset V} (u : V) (fresh : u ∉ s)
      (w : Simple g x y n c s) : Simple g u y (n+1) (g.edge u x + c) (insert u s)

variable {s : Finset V}

theorem Simple.forget (p : Simple g x y n c s) : GroupWalk g x y n c := by
  induction p with
  | nil => exact .nil _
  | cons u _ _ ih => exact .cons u ih

theorem Simple.size (p : Simple g x y n c s) : s.card = n+1 := by
  induction p with
  | nil => simp
  | cons u fresh _ ih => rw [card_insert_of_notMem fresh,ih]

theorem Simple.suffix (p : Simple g x y n c s) (hz : z ∈ s) :
    ∃ m d t, Simple g z y m d t ∧ m ≤ n ∧ d ≤ c := by
  induction p with
  | nil x =>
    obtain rfl := mem_singleton.mp hz
    exact ⟨_,_,_,.nil _,le_rfl,le_rfl⟩
  | @cons x y n c s u fresh w ih =>
    rcases mem_insert.mp hz with rfl | inside
    · exact ⟨_,_,_,.cons _ fresh w,le_rfl,le_rfl⟩
    obtain ⟨m,d,t,q,len,cost⟩ := ih inside
    exact ⟨_,_,_,q,len.trans (Nat.le_succ n),cost.trans (le_add_of_nonneg_left (g.nonneg _))⟩

theorem simplify (p : GroupWalk g x y n c) :
    ∃ m d t, Simple g x y m d t ∧ m ≤ n ∧ d ≤ c := by
  induction p with
  | nil => exact ⟨_,_,_,.nil _,le_rfl,le_rfl⟩
  | @cons x y n c u w ih =>
    obtain ⟨m,d,t,q,len,cost⟩ := ih
    by_cases h : u ∈ t
    · obtain ⟨l,e,s,r,short,cheap⟩ := q.suffix h
      exact ⟨_,_,_,r,by omega,cheap.trans (cost.trans (le_add_of_nonneg_left (g.nonneg _)))⟩
    exact ⟨_,_,_,.cons u h q,by omega,add_le_add_right cost _⟩

theorem shorten [Fintype V] (p : GroupWalk g x y n c) (ne : x ≠ y) :
    ∃ k d, GroupWalk g x y (k+1) d ∧ k+2 ≤ Fintype.card V ∧ k+1 ≤ n ∧ d ≤ c := by
  obtain ⟨m,d,t,q,len,cost⟩ := p.simplify
  cases m with
  | zero =>
    have w := q.forget
    cases w
    exact (ne rfl).elim
  | succ k =>
    exact ⟨k,d,q.forget,q.size.symm.le.trans (card_le_univ t),len,cost⟩

end GroupWalk
end Mettapedia.Cybernetics.DistinctionCalculus
