import Mettapedia.Combinatorics.WitnessRigidity.SensorGradeGap
import Mettapedia.Combinatorics.WitnessRigidity.SensorGradeEssential

/-!
# Group dissimilarities determined by pairs

At a fixed deadline, a pairwise representation can be exact even when
it loses information at larger arities. Among all two-sided perturbations
of pair values the optimal error is half the largest missed gap.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Dissimilarity
open Finset
variable {I : Type*}

abbrev Binary (g : Dissimilarity I) := g.Supported (orderAtMost 2)

noncomputable def pairwise (g : Dissimilarity I) := g.restrict (orderAtMost 2)

theorem binary_pairwise (g : Dissimilarity I) : g.pairwise.Binary :=
  g.supported_restrict _

theorem pairwise_fit {g : Dissimilarity I} {b : ℕ} {d : ℚ} (hd : 0 ≤ d) :
    (∃ h : Dissimilarity I, h.Binary ∧ g.Distorts h b d) ↔
      ∀ s : Finset I, s.card ≤ b → g.birth s - g.pairwise.birth s ≤ 2*d :=
  half_gap (pairs_of_two_le le_rfl) hd

theorem pairwise_exact {g : Dissimilarity I} {b : ℕ} :
    (∃ h : Dissimilarity I, h.Binary ∧ g.Distorts h b 0) ↔
      ∀ s : Finset I, s.card ≤ b → g.Essential s → s.card ≤ 2 :=
  exact_dictionary

variable [DecidableEq I]

def edge (g : Dissimilarity I) (x y : I) := g.birth {x,y}

theorem edge_symm (g : Dissimilarity I) (x y : I) : g.edge x y = g.edge y x := by
  simp only [edge,pair_comm]

@[simp] theorem edge_self (g : Dissimilarity I) (x : I) : g.edge x x = 0 :=
  g.small _ (by simp)

theorem edge_le (g : Dissimilarity I) {s : Finset I} {x y : I} (hx : x ∈ s) (hy : y ∈ s) :
    g.edge x y ≤ g.birth s :=
  g.mono (show ({x,y} : Finset I) ⊆ s from insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩)

theorem pairwise_edge (g : Dissimilarity I) (x y : I) :
    g.pairwise.edge x y = g.edge x y :=
  g.kept (.inr card_le_two)

theorem Binary.edge_max {g : Dissimilarity I} (h : g.Binary)
    {s : Finset I} (big : 1 < s.card) : ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ g.birth s = g.edge x y := by
  obtain ⟨t,sub,large,small,eq⟩ := (pairs_of_two_le (I := I) (k := 2) le_rfl).attain g big
  change t.card ≤ 2 at small
  rw [supported_iff.mp h s] at eq
  obtain ⟨x,y,diff,rfl⟩ := card_eq_two.mp (show t.card = 2 by omega)
  exact ⟨x,sub (by simp),y,sub (by simp),diff,eq⟩

theorem binary_iff (g : Dissimilarity I) :
    g.Binary ↔ ∀ (s : Finset I) (d : ℚ), 0 ≤ d →
      (∀ x ∈ s, ∀ y ∈ s, g.edge x y ≤ d) → g.birth s ≤ d := by
  constructor
  · intro h s d hd pairs
    rcases le_or_gt s.card 1 with tiny | big
    · exact (g.small _ tiny).le.trans hd
    obtain ⟨x,hx,y,hy,_,eq⟩ := Binary.edge_max h big
    exact eq.le.trans (pairs x hx y hy)
  · intro h
    apply supported_iff.mpr
    intro s
    apply le_antisymm (restrict_le ..)
    apply h s _ (g.pairwise.nonneg _)
    intro x hx y hy
    exact (g.pairwise_edge x y).symm.le.trans (g.pairwise.edge_le hx hy)

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Dissimilarity
