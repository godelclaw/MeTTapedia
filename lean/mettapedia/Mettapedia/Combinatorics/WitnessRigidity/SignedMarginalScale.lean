import Mettapedia.Combinatorics.WitnessRigidity.SignedMarginalPositive

/-!
# Lifting integral local counts without rescaling
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
open Finset LocalDistribution
open scoped Classical

variable {V A M : Type*} [Fintype V] [DecidableEq V] [Fintype A] [AddCommGroup M]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → M}

noncomputable section

variable {F : Visible V} {p q : Data V A M}
variable {H : Visible V} {u v : (V → A) → M} {e : V → A}

variable {k N : ℕ} {r : Counts V A} {z : (V → A) → ℤ}
variable {G : SimpleGraph V} {Ω : Type*} {D : System Ω A} {m : Ω → ℕ}
variable {read : Finset V → (V → A) → Ω}

def radius (k : ℕ) : Visible V := fun s => s.card ≤ k

omit [Fintype V] [DecidableEq V] in
theorem lower_radius (k : ℕ) : Lower (radius k : Visible V) :=
  fun _ _ h hu => (card_le_card h).trans hu

def liftCounts (r : Counts V A) : Data V A ℤ := fun s a => (r s a : ℤ)

omit [Fintype V] in
theorem consistent_rows (hr : Rows r N k) : Consistent (radius k) (liftCounts r) := by
  constructor
  · intro s hs a b he
    exact congrArg Nat.cast (hr.local_eq s hs a b he)
  · intro s i hi hs a
    change (insert i s).card ≤ k at hs
    rw [card_insert_of_notMem hi] at hs
    simp only [liftCounts,← Nat.cast_sum,hr.extension s hs i hi]

theorem rows_integer (hr : Rows r N k) (d : V → A) :
    ∃! z : (V → A) → ℤ, (∑ a, z a) = N ∧
      Realizes (radius k) (liftCounts r) z ∧ Sparse d (radius k) z := by
  obtain ⟨z,⟨he,hs⟩,hu⟩ := (iff_unique (lower_radius k) d).mp (consistent_rows hr)
  refine ⟨z,⟨?_,he,hs⟩,fun w h => hu w h.2⟩
  have hh := he ∅ (by simp [radius]) d
  rwa [observe_empty,liftCounts,hr.base] at hh

/-- On each measured scope, nonnegative integer masses are concentrated
on the legal local assignments. -/
structure Legal (G : SimpleGraph V) (k : ℕ) (z : (V → A) → ℤ) : Prop where
  positive : 0 < ∑ a, z a
  nonnegative : ∀ s, s.card ≤ k → ∀ a, 0 ≤ observe z s a
  zero : ∀ s, s.card ≤ k → ∀ a, ¬ Proper G s a → observe z s a = 0

theorem legal_table (hr : Reads G D k read) (ht : Table D m) (d : V → A) :
    ∃ z, (∑ a, z a) = (m D.empty : ℤ) ∧ Sparse d (radius k) z ∧ Legal G k z := by
  obtain ⟨z,⟨he,hrz,hs⟩,_⟩ := rows_integer (hr.rows ht) d
  refine ⟨z,he,hs,?_,?_,?_⟩
  · rw [he]
    exact Nat.cast_pos.mpr ht.positive
  · intro s hl a
    rw [hrz s hl a]
    exact Nat.cast_nonneg _
  · intro s hl a ha
    rw [hrz s hl a,liftCounts,ht.zero _ (hr.bad _ hl a ha),Nat.cast_zero]

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
