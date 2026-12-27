import Mettapedia.Combinatorics.WitnessRigidity.IntervalBoxesCost

/-!
# One freely chosen input of an AND block
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BlockLift
open Finset CommonItem IntervalBoxes
open scoped Classical

variable {U V J : Type*} [Fintype V] [DecidableEq V]

/-- A side of a box specifies a unary predicate per position in the block.
Fix all positions except r to true. -/
def side (A : V → Bool → Prop) (r : V) (b : Bool) : Prop :=
  ∀ i, A i (if i = r then b else true)

/-- The encoding is used only on nonempty sections. -/
noncomputable def encode (P : Bool → Prop) : Option Bool :=
  if P true then (if P false then none else some true) else some false

noncomputable def mass (k : ℕ) (P : Bool → Prop) : ℕ :=
  if ∃ v, P v then fee k (encode P) else 0

theorem decoded {P : Bool → Prop} (n : ∃ v, P v) (b : Bool) :
    accepts (encode P) b ↔ P b := by
  obtain ⟨v,hv⟩ := n
  cases v <;> cases b <;> by_cases a : P true <;> by_cases d : P false <;>
    simp_all [accepts,encode]

omit [Fintype V] in
theorem exclusive (A : V → Bool → Prop) {r s : V} (ne : r ≠ s)
    (a : side A r false) (b : side A s false) : ∀ i, A i true := by
  intro i
  by_cases e : i = r
  · subst i; simpa [ne] using b r
  simpa [e] using a i

theorem unit_bound (A : V → Bool → Prop) :
    ∑ r : V, mass (Fintype.card V) (side A r) ≤ Fintype.card V := by
  by_cases h : ∀ i, A i true
  · have e (r : V) : side A r true := fun i => by simp [h]
    have w (r : V) : mass (Fintype.card V) (side A r) = 1 := by
      by_cases d : side A r false <;>
        simp [mass,encode,fee,e,d,Bool.exists_bool]
    simp [w]
  by_cases a : ∃ r, side A r false
  · obtain ⟨r,hr⟩ := a
    have e (s : V) : ¬side A s true := fun m => h (by simpa [side] using m)
    rw [Fintype.sum_eq_single r]
    · simp [mass,encode,fee,e,hr,Bool.exists_bool]
    intro s ne
    have b : ¬side A s false := fun d => h (exclusive A ne d hr)
    simp [mass,Bool.exists_bool,e,b]
  push Not at a
  have e (s : V) : ¬side A s true := fun m => h (by simpa [side] using m)
  simp [mass,Bool.exists_bool,e,a]

end Mettapedia.Combinatorics.WitnessRigidity.BlockLift
