import Mettapedia.Combinatorics.WitnessRigidity.IsolationBasis
import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingRoutes

/-!
# Local antichain width pays for simultaneous service
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset Isolation
open scoped Classical BigOperators

noncomputable section


variable {X Y Z : Type*} [Fintype X] [Fintype Z] [PartialOrder Y]

def WidthBelow (A : Y → Prop) (y : Y) (k : ℕ) :=
  ∀ u : Finset Y, (∀ a ∈ u, A a) → (∀ a ∈ u, a ≤ y) →
    IsAntichain (· ≤ ·) (↑u : Set Y) → u.card ≤ k

theorem charges (s : Z → Y) (b : Finset Y) :
    ∑ a ∈ b, (above s a).card = ∑ z : Z, (b.filter (fun a => a ≤ s z)).card := by
  simp only [above,card_filter]
  rw [sum_comm]

/-- It suffices to test the thresholds at actual requests. The price at each
supplier depends only on the incomparable demands which it can serve. -/
theorem route_width {d : X → Y} {s : Z → Y} {cap : Z → ℕ} {A : Y → Prop}
    (hd : ∀ x, A (d x))
    (ht : ∀ x, (above d (d x)).card ≤ (above s (d x)).card)
    (hw : ∀ z, WidthBelow A (s z) (cap z)) : Routes d s cap := by
  apply (routes_iff d s cap).mpr
  intro u
  let b := basis (u.image d)
  have he (a : Y) (ha : a ∈ b) := mem_image.mp (basis_subset _ ha)
  have hsub : u ⊆ b.biUnion (above d) := by
    intro x hx
    obtain ⟨a,ha,hle,_⟩ := basis_covers (u.image d) (d x) (mem_image_of_mem d hx) (d x) le_rfl
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_univ _,hle⟩⟩
  apply (card_le_card hsub).trans
  apply card_biUnion_le.trans
  have hc : ∑ a ∈ b, (above d a).card ≤ ∑ a ∈ b, (above s a).card := by
    apply sum_le_sum
    intro a ha
    obtain ⟨x,_,rfl⟩ := he a ha
    exact ht x
  apply hc.trans
  rw [charges,← sum_subset (subset_univ (access d s u))]
  · refine sum_le_sum fun z _ => hw z _ ?_ ?_ ?_
    · intro a ha
      obtain ⟨x,_,rfl⟩ := he a (mem_filter.mp ha).1
      exact hd x
    · exact fun _ ha => (mem_filter.mp ha).2
    intro a ha c hc hne hle
    exact hne ((mem_basis.mp (mem_filter.mp hc).1).2 a
      (basis_subset _ (mem_filter.mp ha).1) hle)
  intro z _ hz
  rw [card_eq_zero,filter_eq_empty_iff]
  intro a ha hle
  obtain ⟨x,hx,rfl⟩ := he a ha
  exact hz (mem_access.mpr ⟨x,hx,hle⟩)

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
