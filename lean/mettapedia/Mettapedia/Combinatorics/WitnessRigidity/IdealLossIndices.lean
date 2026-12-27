import Mettapedia.Combinatorics.WitnessRigidity.IdealLossRelations

/-!
# One family of relations per private set
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IdealLoss
open Finset Matrix SubsetTest ResidualKernel SquarePair
open scoped Classical

variable {K V Y D R : Type*} [Field K] [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [CommRing R] {h t p r : ℕ} {q : ℕ → ℕ}

abbrev Selections (V : Type*) (t p : ℕ) (q : ℕ → ℕ) :=
  ∀ h : Fin (t+1), Choice V t h.val p (q h.val)

abbrev Keys (D : Type*) (t : ℕ) (q : ℕ → ℕ) :=
  Σ H : Label D t, Fin (q H.1.val)

omit [DecidableEq D] in
theorem count : Fintype.card (Keys D t q) = total t (Fintype.card D) q := by
  rw [Fintype.card_sigma,total,Fintype.sum_sigma]
  refine sum_congr rfl fun h _ => ?_
  simp

variable (e : V ⊕ D ≃ Y) (u : Selections V t p q)

def read (w : Keys D t q) : Slice Y t :=
  ⟨merge e w.1.2.val ((u w.1.1).test w.2).val,by
    rw [merge,card_map,card_disjSum,((u w.1.1).test w.2).property,w.1.2.property]
    exact Nat.sub_add_cancel (Nat.le_of_lt_succ w.1.1.isLt)⟩

noncomputable def row (u : Selections V t p q) (w : Keys D t q) : D :=
  pick w.1.2 ((u w.1.1).use w.2)

omit [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] in
theorem inside (w : Keys D t q) : row u w ∈ w.1.2.val := pick_mem _ _

noncomputable def relations : Relations Y D (Keys D t q) t p where
  use := row u
  base w := merge e (w.1.2.val.erase (row u w)) ((u w.1.1).base w.2)
  size w := by
    rw [merge,card_map,card_disjSum,card_erase_of_mem (inside _ _),w.1.2.property]
    have := (u w.1.1).size w.2
    have := ((u w.1.1).use w.2).isLt
    omega

end Mettapedia.Combinatorics.WitnessRigidity.IdealLoss
