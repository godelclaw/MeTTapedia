import Mettapedia.Combinatorics.WitnessRigidity.IdealLossIndices

/-!
# Local certificates give a universal nullity bound
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IdealLoss
open Finset Matrix SubsetTest ResidualKernel SquarePair
open scoped Classical

variable {K V Y D R : Type*} [Field K] [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [CommRing R] {h t p r : ℕ} {q : ℕ → ℕ}

variable [DecidableEq Y] (e : V ⊕ D ≃ Y) (u : Selections V t p q)

omit [Fintype V] in
theorem independent (a : ∀ h : Fin (t+1), Fin h.val → V → K)
    (ok : ∀ h, IsUnit (minor (u h) (a h))) :
    IsUnit ((columns (relations e u) (via e (generic K))).submatrix (read e u) id) := by
  apply leading _ (fun H : Label D t => H.1.val)
  · intro H
    have unit := generic_minor (u H.1) (a H.1) (ok H.1) H.2
    refine Eq.mpr (congrArg IsUnit ?_) unit
    ext i j
    exact on_block e (generic K) _ _ H.2.val _ (inside u ⟨H,j⟩) (read e u ⟨H,i⟩) rfl
  · intro H G ne le i j
    have bad : H.2.val ≠ G.2.val := fun eq => ne (label_inj (a₁ := H) (a₂ := G) eq)
    have bound : G.2.val.card ≤ H.2.val.card := by rw [H.2.property,G.2.property]; exact le
    exact off_block e (generic K) _ _ _ _ _ (inside u ⟨G,j⟩) bad bound (read e u ⟨H,i⟩) rfl

variable [Fintype Y]

/-- Characteristic p. In the case p = 3 the minor columns are core linear
forms multiplied by monomials of one degree less than the test layer. -/
theorem bound (B : D → Y → K) (m : Fintype.card V = 2*t)
    (n : Fintype.card Y = 2*t+Fintype.card D) (ch : (p : K) = 0)
    (cert : Certified K V t p q) :
    (matrix t B).rank + total t (Fintype.card D) q ≤ (Fintype.card Y).choose t := by
  let v : V ⊕ D ≃ Y := Fintype.equivOfCardEq (by rw [Fintype.card_sum,m,n])
  choose s a ok using fun h : Fin (t+1) => cert h.val (Nat.le_of_lt_succ h.isLt)
  have inv := independent v s a ok
  have loss := extend (relations v s) B (via v (generic K)) (read v s) n ch inv
  rw [count] at loss
  exact loss

end Mettapedia.Combinatorics.WitnessRigidity.IdealLoss
