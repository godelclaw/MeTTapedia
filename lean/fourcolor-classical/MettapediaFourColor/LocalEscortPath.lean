import MettapediaFourColor.LocalDensity
import MettapediaFourColor.LocalPad
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mettapedia.GraphTheory.FiniteDegree

/-!
# A cheap interval on the alternating target cycles

Cut a two-regular graph H at b edges B. Exactly b components of
the result meet B. If D is any collection of at most 2b edges,
one such component meets at most four of their ends, with
multiplicity. Its number of vertices is unrestricted.
-/
namespace FourColor.Augment.Local.Escort
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G M N A B D H : SimpleGraph V} {p q : V → F2} {x y : V}

variable [Fintype V]

def ends (c : H.ConnectedComponent) (D : SimpleGraph V) : ℕ :=
  ∑ i : c, D.degree i.val

theorem all_ends [Fintype H.ConnectedComponent] (D : SimpleGraph V) :
    (∑ c : H.ConnectedComponent, ends c D) = 2 * size D := by
  classical
  rw [size,← sum_degrees_eq_twice_card_edges]
  refine Eq.trans ?_ (Fintype.sum_fiberwise H.connectedComponentMk _)
  unfold ends
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_bij'
    (fun i _ => (⟨i.val,(c.mem_supp_iff i.val).mp i.property⟩ :
      {x // H.connectedComponentMk x = c}))
    (fun i _ => (⟨i.val,(c.mem_supp_iff i.val).mpr i.property⟩ : c))
  · simp
  · simp
  · intros; rfl
  · intros; rfl
  intro i _
  exact degree_instance_independent _ _ _

theorem split (h : B ≤ H) (i : V) :
    (H \ B).degree i + B.degree i = H.degree i := by
  have e : (H \ B).neighborFinset i = H.neighborFinset i \ B.neighborFinset i := by
    ext; simp
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree,e]
  exact Finset.card_sdiff_add_card_eq_card (fun j m => by
    rw [mem_neighborFinset] at *
    exact h m)

theorem path_ends (h : B ≤ H) (two : ∀ i, H.degree i = 2)
    (c : (H \ B).ConnectedComponent) : ends c B = 0 ∨ ends c B = 2 := by
  have sum : 2 * size c.toSimpleGraph + ends c B = Fintype.card c * 2 := by
    rw [size,← sum_degrees_eq_twice_card_edges,ends,← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl (g := fun _ => 2) ?_) (by simp)
    intro i _
    have row : c.toSimpleGraph.degree i = (H \ B).degree i.val := by
      convert degree_induce_of_neighborSet_subset (G := H \ B) (s := c.supp)
        (v := i) (fun j a => (c.mem_supp_congr_adj a).mp i.property) using 1
      exact degree_instance_independent _ _ _
    exact congrArg (· + B.degree i.val) ((degree_instance_independent i _ _).trans row) |>.trans
      ((split h _).trans (two _))
  have v := c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← edgeFinset_card] at v
  unfold size at sum
  omega

theorem cheap (h : B ≤ H) (two : ∀ i, H.degree i = 2)
    (pos : 0 < size B) (budget : size D ≤ 2 * size B) :
    ∃ c : (H \ B).ConnectedComponent, ends c B = 2 ∧ ends c D ≤ 4 := by
  classical
  let _ := Fintype.ofFinite (H \ B).ConnectedComponent
  by_contra! no
  have u : ∀ c : (H \ B).ConnectedComponent, 5 * ends c B ≤ 2 * ends c D := by
    intro c
    rcases path_ends h two c with e|e
    · simp [e]
    have := no c e
    omega
  have v := Finset.sum_le_sum (s := Finset.univ) fun c _ => u c
  rw [← Finset.mul_sum,← Finset.mul_sum,all_ends,all_ends] at v
  omega

end
end FourColor.Augment.Local.Escort
