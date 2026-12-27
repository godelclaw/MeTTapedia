import Mettapedia.Combinatorics.WitnessRigidity.BalancedChainsTraversal

/-!
# Balanced maximal chains for every integral multiplicity

A family of g maximal chains can visit each rank as evenly as possible.
This includes multiplicities exceeding the number of points at a rank.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalancedChains
open Finset CirculationRounding
open scoped Classical

variable {m g r : ℕ}

abbrev Paths (m g : ℕ) := Fin g → ℕ → Cube m

def fibre (p : Paths m g) (x : Cube m) :=
  univ.filter (fun i => p i x.card = x)

structure Balanced (p : Paths m g) : Prop where
  size : ∀ i r, r ≤ m → (p i r).card = r
  mono : ∀ i r s, r ≤ s → s ≤ m → p i r ⊆ p i s
  near : ∀ x y, x.card = y.card → (fibre p x).card ≤ (fibre p y).card + 1

theorem of_rounding {σ : Equiv.Perm (State m g)}
    (h : Rounded (mass g) (edge g) σ) : Balanced (fun i r => (walk σ r i).1) := by
  refine ⟨fun i _ => rank h i, fun i _ _ => nested h i, ?_⟩
  intro x y eq
  unfold fibre
  dsimp only
  rw [visit_card h, visit_card h]
  exact h.near (by unfold mass; rw [eq])

theorem exists_balanced (m g : ℕ) : ∃ p : Paths m g, Balanced p := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun _ _ _ => by simp [fibre]⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨fun _ _ => ∅, fun _ _ le => ?_, fun _ _ _ _ _ => Subset.refl _,
      fun x y _ => ?_⟩
    · simp [Nat.eq_zero_of_le_zero le]
    · have eq : x = y := Subsingleton.elim _ _
      rw [eq]
      exact Nat.le_succ _
  obtain ⟨σ, h⟩ := (circulation hg m).round (no_loops hm g)
  exact ⟨_, of_rounding h⟩

end Mettapedia.Combinatorics.WitnessRigidity.BalancedChains
