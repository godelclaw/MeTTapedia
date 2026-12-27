import Mettapedia.Combinatorics.WitnessRigidity.BinaryCutNegative

/-!
# Common items in a family of private sets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CommonItem
open Finset
open scoped Classical

variable {I J U : Type*} [DecidableEq I]

abbrev Letter (U : Type*) := U → Bool
abbrev Input (I U : Type*) := I → Letter U

def full : Letter U := fun _ => true
def center : Input I U := fun _ => full
def hit (x : Input I U) := ∃ b, ∀ i, x i b = true
def miss (x : Input I U) := ¬ hit x

/-- Only players in the given set are allowed to vary. -/
def Live (s : Finset I) (x : Input I U) := ∀ i ∉ s, x i = full

/-- Product boxes are given directly by their allowed letters at each player. -/
def On (A : J → I → Letter U → Prop) (j : J) (x : Input I U) := ∀ i, A j i (x i)

structure Covers (R : Input I U → Prop) (s : Finset I) (t : Finset J)
    (A : J → I → Letter U → Prop) : Prop where
  right : ∀ x, Live s x → (R x ↔ ∃ j ∈ t, On A j x)

structure Tiles (R : Input I U → Prop) (s : Finset I) (t : Finset J)
    (A : J → I → Letter U → Prop) : Prop extends Covers R s t A where
  unique : ∀ x, Live s x → ∀ j ∈ t, ∀ k ∈ t, On A j x → On A k x → j = k

variable {s : Finset I} {t : Finset J} {A : J → I → Letter U → Prop}

omit [DecidableEq I] in
theorem center_live (s : Finset I) : Live s (center : Input I U) := fun _ _ => rfl

omit [DecidableEq I] in
theorem center_hit [Nonempty U] : hit (center : Input I U) := ⟨Classical.arbitrary U,fun _ => rfl⟩

omit [DecidableEq I] in
theorem splice {R : Input I U → Prop} (h : Covers R s t A) {j : J} (hj : j ∈ t)
    {x y : Input I U} (a : On A j x) (b : On A j y) {z : Input I U}
    (live : Live s z) (pick : ∀ i, z i = x i ∨ z i = y i) : R z := by
  apply (h.right z live).mpr
  refine ⟨j,hj,fun i => ?_⟩
  rcases pick i with e|e
  · rw [e]; exact a i
  rw [e]; exact b i

end Mettapedia.Combinatorics.WitnessRigidity.CommonItem
