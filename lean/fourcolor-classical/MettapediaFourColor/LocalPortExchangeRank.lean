import MettapediaFourColor.LocalPortExchangeOrder

/-!
# A local test for a proposed exchange order
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} {p q t : W → Ink} {i j r : W} {a : Ink}
  {K : W → Prop}

/-- The order may contain ties. Only reciprocal requests may tie. -/
def Ranks (G : SimpleGraph W) (p q : W → Ink) (h : W → ℕ) :=
  ∀ ⦃i j⦄, G.Adj i j → q i = p j → h j ≤ h i ∧ (h i = h j → q j = p i)

theorem Ranks.reversible {h : W → ℕ} (rank : Ranks G p q h) :
    Reversible G p q (fun _ => True) := by
  have fall {u v} (r : ReflTransGen (Arc G p q) u v) : h v ≤ h u := by
    induction r with
    | refl => exact le_rfl
    | tail _ e ih => exact le_trans (rank e.2.2.1 e.2.2.2).1 ih
  intro i j w path
  obtain ⟨le,k⟩ := rank w.2.2.1 w.2.2.2
  exact k (le_antisymm (fall path) le)

open Finset in
theorem ranks_iff [Finite W] (proper : Proper G q) :
    Plan G p q (fun _ => True) ↔ ∃ h, Ranks G p q h := by
  rw [plan_iff proper]
  refine ⟨fun ok => ?_,fun ⟨_,r⟩ => r.reversible⟩
  let := Fintype.ofFinite W
  let group := fun i => univ.filter (ReflTransGen (Arc G p q) i)
  have mem (i j) : j ∈ group i ↔ ReflTransGen (Arc G p q) i j := by simp [group]
  refine ⟨fun i => (group i).card,?_⟩
  intro i j e r
  have w : Arc G p q i j := ⟨trivial,trivial,e,r⟩
  have sub : group j ⊆ group i := fun k h => (mem _ _).mpr (((mem _ _).mp h).head w)
  refine ⟨card_le_card sub,fun tie => ok w ?_⟩
  have eq := eq_of_subset_of_card_le sub (le_of_eq tie)
  apply (mem _ _).mp
  rw [eq]
  exact (mem _ _).mpr .refl

end
end FourColor.Augment.Local.Port.Vertex.Exchange
