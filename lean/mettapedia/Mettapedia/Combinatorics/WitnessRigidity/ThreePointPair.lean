import Mettapedia.Combinatorics.WitnessRigidity.ThreePointSpan
import Mettapedia.Combinatorics.WitnessRigidity.SortedBudgetLive

/-!
# Three atoms suffice in the two-marginal transport problem
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
open Finset JointTest LinearBudget
open scoped Classical

variable {X I : Type*} [Lattice X]
variable {f : X → ℝ} {x y z : X}

noncomputable section

universe u
variable {U V : Type u} [LinearOrder U] [LinearOrder V]
variable [Fintype U] [Fintype V] {π ρ : U × V → ℝ}

omit [LinearOrder U] [LinearOrder V] in
theorem margins_joint (hp : ∀ a, 0 ≤ π a) (hq : ∀ a, 0 ≤ ρ a)
    (he : Recorded marginals π ρ) :
    ∃ p q, Joint p q π ∧ Joint p q ρ := by
  refine ⟨fun x => ∑ y, π (x,y),fun y => ∑ x, π (x,y),
    ⟨hp,fun _ => rfl,fun _ => rfl⟩,hq,fun x => ?_,fun y => ?_⟩
  · rw [← rows,← rows,he _]
  · rw [← cols,← cols,he _]

theorem margins_determine : Determines (marginals (X := U) (Y := V)) := by
  intro π ρ hp hq hs ht he
  obtain ⟨p,q,hπ,hρ⟩ := margins_joint hp hq he
  apply recovered hp hq hs ht _ ((hπ.left 1).trans (hρ.left 1).symm)
  intro x y hn
  by_cases h : x.1 ≤ y.1
  · refine ⟨fun a => x.2 ≤ a.2,fun _ _ h h' => h'.trans h.2,le_rfl,fun hy => hn ⟨h,hy⟩,?_⟩
    exact (hπ.right (bit (x.2 ≤ ·))).trans (hρ.right _).symm
  · refine ⟨fun a => x.1 ≤ a.1,fun _ _ h h' => h'.trans h.1,le_rfl,h,?_⟩
    exact (hπ.left (bit (x.1 ≤ ·))).trans (hρ.left _).symm

theorem unary {Y : Type*} [LinearOrder Y] (g : Y → ℝ) : Modular g := by
  intro x y
  rcases le_total x y with h|h
  · rw [inf_eq_left.mpr h,sup_eq_right.mpr h]
  · rw [inf_eq_right.mpr h,sup_eq_left.mpr h,add_comm]

omit [Fintype U] [Fintype V] in
theorem margins_modular (i : U ⊕ V) : Modular (marginals i) := by
  intro x y
  cases i with
  | inl a => exact unary (point a) x.1 y.1
  | inr b => exact unary (point b) x.2 y.2

theorem pair_iff {g : U × V → ℝ} :
    SortedBudget.Fits SortedBudget.Chain g ↔ Test g := by
  rw [SortedBudget.sorted_iff,← iff_test margins_modular margins_determine]
  constructor
  · intro h π ρ hp hq ho he
    obtain ⟨_,_,hπ,hρ⟩ := margins_joint hp hq he
    exact h hπ hρ ho
  · exact fun h _ _ _ _ hπ hρ ho => h hπ.nn hρ.nn ho (matched hπ hρ)

end

end Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
