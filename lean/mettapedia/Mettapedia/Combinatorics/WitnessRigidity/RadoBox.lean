import Mettapedia.Combinatorics.WitnessRigidity.RadoAffine

/-!
# Interpolation with arbitrary degrees and label quotas on grids
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Rado
open scoped Classical
open Finset Module Locus
variable {I X : Type*} [Fintype I] [DecidableEq I] {p : X → I → F} {b : I → ℕ}

variable [Fintype X] {J : Type*} [Fintype J] [DecidableEq J]

/-- A complete grid whose affine automorphisms act transitively. -/
structure Complete (p : X → I → F) (b : I → ℕ) : Prop where
  grid : Grid p b
  inj : Function.Injective p
  card : Fintype.card (Index b) = Fintype.card X
  move : ∀ x y, ∃ e : Equiv.Perm X, e x = y ∧ Affine p e

theorem Complete.homogeneous (h : Complete p b) (d : ℕ) :
    Homogeneous (space p b d) := by
  intro x y
  obtain ⟨e,t,a⟩ := h.move x y
  exact ⟨e,t,fun _ k => affine_space h.grid a k⟩

theorem Complete.rank (h : Complete p b) (d : ℕ) :
    finrank F (space p b d) = cost b d :=
  grid_rank h.grid h.inj h.card d

theorem Complete.menu (h : Complete p b) (d : J → ℕ) :
    (∃ c : X → J, Interpolates (fun j => space p b (d j)) c) ↔
      Fintype.card X ≤ ∑ j, cost b (d j) := by
  rw [capacity_iff (fun j => h.homogeneous (d j))]
  simp_rw [h.rank]

theorem Complete.quotas (h : Complete p b) (d q : J → ℕ) :
    (∃ c : X → J, Interpolates (fun j => space p b (d j)) c ∧
      ∀ j, Fintype.card (Fiber c j) ≤ q j) ↔
      Fintype.card X ≤ ∑ j, min (q j) (cost b (d j)) := by
  rw [quota_iff (fun j => h.homogeneous (d j))]
  simp_rw [h.rank]

theorem Complete.prescribe (h : Complete p b) (d q : J → ℕ)
    (cap : ∀ j, q j ≤ cost b (d j)) (total : ∑ j, q j = Fintype.card X) :
    ∃ c : X → J, Interpolates (fun j => space p b (d j)) c ∧
      ∀ j, Fintype.card (Fiber c j) = q j := by
  exact prescribed_tables (fun j => h.homogeneous (d j))
    (fun j => (h.rank _).symm ▸ cap j) total

theorem Complete.uniform (h : Complete p b) (d n : ℕ) :
    (∃ c : X → Fin n, Interpolates (fun _ => space p b d) c) ↔
      Fintype.card X ≤ n * cost b d := by
  simpa using h.menu (fun _ : Fin n => d)

end Mettapedia.Combinatorics.WitnessRigidity.Rado
