import Mettapedia.Combinatorics.WitnessRigidity.CostExamples

/-!
# Generating all feasible restriction thresholds

A single guarded literal handles interiors of the region.
On an exposed face with 2P = c, one of three two-literal
generators can be removed. Their outside sizes are 3, 4 and 6.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

variable {c n P Q d m U V : ℕ} {D E : Diagram}

open Examples

theorem Region.swap (h : Region c n P Q) : Region c n Q P := by
  rcases h with ⟨_,_,_,_,_,_,_,_⟩
  constructor <;> omega

theorem Region.three (h : Region 3 n P Q) (o : P ≤ Q) : Admits 3 n P Q := by
  rcases h with ⟨_,_,_,_,_,_,_,_⟩
  by_cases k : n = 4
  · subst n
    by_cases p : P = 2
    · have a : Admits 3 4 2 4 := ⟨_,skew_tree,rfl,rfl,skew_cost⟩
      exact a.weaken (by omega) (by omega)
    have a : Admits 3 4 3 3 := ⟨_,middle_tree,rfl,rfl,middle_cost⟩
    exact a.weaken (by omega) (by omega)
  by_cases q : Q = 2
  · have a := Admits.grow (c := 3) (n := n) cost7_grows rfl
      (by change 7 ≤ n; omega) cost7_cost
    exact a.weaken (by omega) (by omega)
  have a := Admits.grow (c := 3) (n := n) cost5_grows rfl
    (by change 5 ≤ n; omega) cost5_cost
  exact a.weaken (by omega) (by omega)

theorem Admits.pairs (u : Formula E) (i : D.Partial 1 P)
    (j : E.Partial 1 Q) (k : D.Within 2 2 (.inl false)) (p : 2 ≤ P+Q)
    (a : (node false D E).Grows) (d : D.c + E.c = 4) (m : D.n + E.n ≤ n) :
    Admits 4 n 2 (P+Q) :=
  grow a d m ((i.pair j).finish ((k.weaken le_rfl p).kill u))

theorem Region.four (h : Region 4 n 2 Q) (o : 2 ≤ Q) : Admits 4 n 2 Q := by
  rcases h with ⟨_,_,_,_,_,_,_,_⟩
  by_cases a : n = 6
  · subst n
    have e : Admits 4 6 2 6 := ⟨_,.node false pair3_tree pair3_tree,rfl,rfl,
      (pair3_cost.pair pair3_cost).finish
        ((pair3_zero.weaken le_rfl (by decide : 2 ≤ 3+3)).kill pair3_tree)⟩
    exact e.weaken le_rfl (by omega)
  by_cases b : n = 7
  · subst n
    exact (Admits.pairs pair4_tree pair3_cost pair4_cost pair3_zero (by decide)
      (pair4_grows.right false pair3_tree) rfl le_rfl).weaken le_rfl (by omega)
  by_cases l : n < 10
  · exact (Admits.pairs pair4_tree pair4_cost pair4_cost pair4_zero (by decide)
      (pair4_grows.right false pair4_tree) rfl
      (by change 8 ≤ n; omega)).weaken le_rfl (by omega)
  by_cases m : n < 12
  · exact (Admits.pairs pair6_tree pair4_cost pair6_cost pair4_zero (by decide)
      (pair6_grows.right false pair4_tree) rfl
      (by change 10 ≤ n; omega)).weaken le_rfl (by omega)
  exact (Admits.pairs pair6_tree pair6_cost pair6_cost pair6_zero (by decide)
    (pair6_grows.right false pair6_tree) rfl
    (by change 12 ≤ n; omega)).weaken le_rfl o

theorem Region.shrink (h : Region c n P Q) (p : 2*P = c) (o : P ≤ Q) (d : 6 ≤ c) :
    Region (c-2) (n-3) (P-1) (Q-3) ∧ 3 ≤ Q ∨
    Region (c-2) (n-4) (P-1) (Q-2) ∧ 2 ≤ Q ∨
    Region (c-2) (n-6) (P-1) (Q-1) ∧ 1 ≤ Q := by
  rcases h with ⟨_,_,_,_,_,_,_,_⟩
  by_cases l : n < 2*c
  · left
    exact ⟨by constructor <;> omega,by omega⟩
  by_cases r : n < 3*c
  · right; left
    exact ⟨by constructor <;> omega,by omega⟩
  right; right
  exact ⟨by constructor <;> omega,by omega⟩

theorem Region.generate (h : Region c n P Q) (d : 3 ≤ c) : Admits c n P Q := by
  induction c using Nat.strong_induction_on generalizing n P Q with
  | h c ih =>
    have ordered (P Q) (o : P ≤ Q) (r : Region c n P Q) : Admits c n P Q := by
      have l := r.lo
      have v := r.size
      by_cases k : c = 3
      · subst c
        exact r.three o
      by_cases p : 2*P = c
      · by_cases s : c = 4
        · have e : P = 2 := by omega
          subst P c
          exact r.four o
        have m : 6 ≤ c := by omega
        rcases r.shrink p o m with ⟨g,i⟩|⟨g,i⟩|⟨g,i⟩
        · have z := (ih _ (by omega) g (by omega)).extend pair3_tree
            (d := 2) (m := 3) rfl rfl pair3_cost
          rwa [Nat.sub_add_cancel (by omega : 2 ≤ c),Nat.sub_add_cancel (by omega : 3 ≤ n),
            Nat.sub_add_cancel (by omega : 1 ≤ P),Nat.sub_add_cancel i] at z
        · have z := (ih _ (by omega) g (by omega)).extend pair4_tree
            (d := 2) (m := 4) rfl rfl pair4_cost
          rwa [Nat.sub_add_cancel (by omega : 2 ≤ c),Nat.sub_add_cancel (by omega : 4 ≤ n),
            Nat.sub_add_cancel (by omega : 1 ≤ P),Nat.sub_add_cancel i] at z
        have z := (ih _ (by omega) g (by omega)).extend pair6_tree
          (d := 2) (m := 6) rfl rfl pair6_cost
        rwa [Nat.sub_add_cancel (by omega : 2 ≤ c),Nat.sub_add_cancel (by omega : 6 ≤ n),
          Nat.sub_add_cancel (by omega : 1 ≤ P),Nat.sub_add_cancel i] at z
      have g : Region (c-1) (n-1) (P-1) (Q-1) := by
        rcases r with ⟨_,_,_,_,_,_,_,_⟩
        constructor <;> omega
      have z := (ih _ (by omega) g (by omega)).extend unit_tree
        (d := 1) (m := 1) rfl rfl unit_cost
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ c),Nat.sub_add_cancel (by omega : 1 ≤ n),
        Nat.sub_add_cancel (by omega : 1 ≤ P),Nat.sub_add_cancel (by omega : 1 ≤ Q)] at z
    rcases le_total P Q with x|x
    · exact ordered P Q x h
    exact (ordered Q P x h.swap).swap

/-- All feasible pairs of budgets, including budgets larger than
the number of outside variables. -/
theorem thresholds_iff (d : 3 ≤ c) : Admits c n P Q ↔ Region c n P Q := by
  refine ⟨?_,fun h => h.generate d⟩
  rintro ⟨D,t,rfl,rfl,h⟩
  exact h.region t (by omega)

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
