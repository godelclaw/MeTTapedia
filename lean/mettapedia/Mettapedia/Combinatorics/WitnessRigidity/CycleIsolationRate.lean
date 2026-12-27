import Mettapedia.Combinatorics.WitnessRigidity.CycleIsolationFamily

/-!
# Thirteen choices per four sites over every even cycle
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CycleIsolation
open Finset DynamicCover Profile ForestCut DistinctGraph CycleVolume MenuForce
open scoped Classical

variable {V : Type*} {u v w : V} {l p : List V} {x y z : V → Colour}
variable {a b : Colour}

theorem power (n : ℕ) (len : 6 ≤ n) : 13^n ≤ (3 * 2^(n-2))^4 := by
  induction n, len using Nat.le_induction with
  | base => decide
  | succ n len ih =>
    rw [pow_succ 13,show n+1-2 = (n-2)+1 by omega,pow_succ (2:ℕ),← mul_assoc,
      mul_pow _ 2]
    exact Nat.mul_le_mul ih (by decide)

theorem enough (nd : l.Nodup) (long : 3 ≤ l.length) (even : l.length % 2 = 0) :
    ∃ f : Family Exclusion l.toFinset, 13^l.length ≤ f.size^4 ∧
      ∀ i, Closed (Diff (f.word i)) l := by
  obtain ⟨f,ok,eq,_⟩ := cycle nd long
  refine ⟨f,?_,ok⟩
  rw [eq even]
  by_cases small : l.length = 4
  · rw [small]
    decide
  exact (power l.length (by omega)).trans (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)

theorem isolated {E : V → V → Prop} {s : Finset V} (thin : Thin E s) (sym : Std.Symm E)
    (nd : l.Nodup) (long : 3 ≤ l.length) (h : Closed E l) (sub : l.toFinset ⊆ s)
    (even : l.length % 2 = 0) : Supply Exclusion 13 E l.toFinset := by
  obtain ⟨f,le,good⟩ := enough nd long even
  refine ⟨f,?_,?_⟩
  · rwa [List.toFinset_card_of_nodup nd]
  exact fun i u hu v hv e =>
    (thin.control sym nd long h (good i) sub u hu v (sub hv) e).2.elim id Ne.symm

end Mettapedia.Combinatorics.WitnessRigidity.CycleIsolation
