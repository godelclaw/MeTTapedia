import Mettapedia.Combinatorics.WitnessRigidity.BinaryCutComplement

/-!
# Rank cost of both outcomes of a deterministic communication tree
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryCut
open Finset Matrix JointRank
open scoped Classical

variable {X Y I K : Type*} [Field K] [Fintype X] [Fintype Y] [Fintype I]

/-- Each internal node can apply any predicate on one side. The path is public. -/
inductive Tree (X Y : Type*) where
  | leaf (label : Prop)
  | ask (side : (X → Prop) ⊕ (Y → Prop)) (yes no : Tree X Y)

def read (s : (X → Prop) ⊕ (Y → Prop)) (x : X) (y : Y) :=
  Sum.elim (fun f => f x) (fun g => g y) s

def Tree.depth : Tree X Y → ℕ
  | .leaf _ => 0
  | .ask _ t u => max t.depth u.depth + 1

noncomputable def Tree.value : Tree X Y → X → Y → Prop
  | .leaf b, _, _ => b
  | .ask s t u, x, y => if read s x y then t.value x y else u.value x y

theorem gate (K : Type*) [Field K] (S : X → Y → Prop) (b : Prop)
    (s : (X → Prop) ⊕ (Y → Prop)) :
    (table K (fun x y => (read s x y ↔ b) ∧ S x y)).rank ≤ (table K S).rank := by
  cases s with
  | inl f =>
    have e := masked_rank (fun (_ : Unit) x => (f x ↔ b)) (fun _ _ => True) (fun _ => S) K ()
    unfold masked at e
    simpa [read] using e
  | inr g =>
    have e := masked_rank (fun (_ : Unit) _ => True) (fun _ y => (g y ↔ b)) (fun _ => S) K ()
    unfold masked at e
    simpa [read] using e

theorem branch (K : Type*) [Field K] (s : (X → Prop) ⊕ (Y → Prop)) (S T : X → Y → Prop) :
    (table K fun x y => if read s x y then S x y else T x y).rank ≤
      (table K S).rank + (table K T).rank := by
  have eq : (table K fun x y => if read s x y then S x y else T x y) =
      table K (fun x y => (read s x y ↔ True) ∧ S x y) +
      table K (fun x y => (read s x y ↔ False) ∧ T x y) := by
    ext x y
    by_cases h : read s x y <;> simp [h,table]
  rw [eq]
  exact (EdgeRank.addition ..).trans (Nat.add_le_add (gate ..) (gate ..))

theorem leaf_rank (K X Y : Type*) [Field K] [Fintype Y] (b : Prop) :
    (table K (fun (_ : X) (_ : Y) => b)).rank +
    (table K (fun (_ : X) (_ : Y) => ¬b)).rank ≤ 1 := by
  have le : (Matrix.of fun (_ : X) (_ : Y) => (1:K)).rank ≤ 1 := by
    simpa [vecMulVec] using rank_vecMulVec_le (fun _ : X => (1:K)) (fun _ : Y => (1:K))
  have z : (Matrix.of fun (_ : X) (_ : Y) => (0:K)) = 0 := rfl
  by_cases h : b <;> simpa [table,h,z] using le

theorem charge (K : Type*) [Field K] (t : Tree X Y) :
    (table K t.value).rank + (table K (opposite t.value)).rank ≤ 2^t.depth := by
  induction t with
  | leaf b => exact leaf_rank K X Y b
  | ask s u v hu hv =>
    have a := branch K s u.value v.value
    have e : opposite (Tree.ask s u v).value =
        fun x y => if read s x y then opposite u.value x y else opposite v.value x y := by
      funext x y
      by_cases h : read s x y <;> simp [opposite,Tree.value,h]
    have b := branch K s (opposite u.value) (opposite v.value)
    rw [e,Tree.depth,pow_succ]
    apply (Nat.add_le_add a b).trans
    have x : 2^u.depth ≤ 2^max u.depth v.depth := Nat.pow_le_pow_right (by decide) (le_max_left ..)
    have y : 2^v.depth ≤ 2^max u.depth v.depth := Nat.pow_le_pow_right (by decide) (le_max_right ..)
    omega

end Mettapedia.Combinatorics.WitnessRigidity.BinaryCut
