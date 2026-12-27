import Mettapedia.Combinatorics.WitnessRigidity.IntervalBoxesLift

/-!
# The cost of a Boolean interval depends only on its forbidden coordinates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntervalBoxes
open Finset CommonItem
open scoped Classical

variable {I U B : Type*} [Fintype I] [LinearOrder I] [Fintype U] [DecidableEq U] [Fintype B]

def common (x : Input I U) (b : U) : Bool := decide (∀ i, x i b = true)

def fee (k : ℕ) (a : Option Bool) : ℕ := if a = some false then k else 1

omit [Fintype U] [DecidableEq U] in
theorem test_cost (b : U) (a : Option Bool) :
    Count (literal (common (I := I)) b a) True (fee (Fintype.card I) a) := by
  cases a with
  | none =>
    have u : Tiles (literal (common (I := I)) b none) univ (univ : Finset Unit)
        (fun _ _ _ => True) := by
      exact ⟨⟨fun x _ => by simp [literal,accepts,On]⟩,fun _ _ _ _ _ _ _ _ => Subsingleton.elim ..⟩
    simpa [fee] using label (u := True) u.toCovers (fun _ => u)
  | some a =>
    cases a with
    | true =>
      have u : Tiles (literal (common (I := I)) b (some true)) univ (univ : Finset Unit)
          (fun _ _ x => x b = true) := by
        exact ⟨⟨fun x _ => by simp [literal,accepts,On,common]⟩,fun _ _ _ _ _ _ _ _ => Subsingleton.elim ..⟩
      simpa [fee] using label (u := True) u.toCovers (fun _ => u)
    | false =>
      have u : Tiles (literal (common (I := I)) b (some false)) univ (univ : Finset I)
          (fun j i x => check j i (x b)) := by
        constructor
        · constructor
          intro x _
          simpa [literal,accepts,On,common] using first (fun i => x i b)
        intro x _ j _ k _ a d
        exact only (v := fun i => x i b) a d
      simpa [fee] using label (u := True) u.toCovers (fun _ => u)

def price (C : B → U → Option Bool) (k : ℕ) := ∑ b, ∏ u, fee k (C b u)

def any (y : U → Bool) := ∃ i, y i = true

theorem upper {C : B → U → Option Bool} (h : DisjointCover any C) :
    Count (hit (I := I) (U := U)) True (price C (Fintype.card I)) := by
  have e : (fun x : Input I U => any (common x)) = hit := by
    funext x
    simp [any,hit,common]
  rw [← e]
  exact lift h common (fun b j => fee (Fintype.card I) (C b j)) (fun b j => test_cost _ _)

omit [DecidableEq U] in
theorem polynomial (C : B → U → Option Bool) (k : ℕ) :
    price C k = ∑ b, k ^ (univ.filter fun u => C b u = some false).card := by
  simp [price,fee,← prod_filter]

end Mettapedia.Combinatorics.WitnessRigidity.IntervalBoxes
