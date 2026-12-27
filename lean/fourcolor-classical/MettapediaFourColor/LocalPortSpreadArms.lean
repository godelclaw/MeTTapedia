import MettapediaFourColor.LocalPortSpreadPaint

/-!
# The subdivided graph has maximum degree at most three
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Sheets
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p : V → F2} {x y z : V}

def arms (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → F2) :
    Place V → Finset (Place V)
  | .inl i => (G.neighborFinset i).image (slot p i)
  | .inr e => (Finset.univ.filter fun i => i ∈ e).image Sum.inl

theorem cap (reg : Regular G) (p : V → F2) (u : Place V) : (arms G p u).card ≤ 3 := by
  cases u with
  | inl x => exact Finset.card_image_le.trans (reg x).le
  | inr e =>
    obtain ⟨⟨a,b⟩⟩ := e
    have r : Finset.univ.filter (fun i => i ∈ s(a,b)) ⊆ ({a,b} : Finset V) := by
      intro i h
      simpa using Sym2.mem_iff.mp (Finset.mem_filter.mp h).2
    exact Finset.card_image_le.trans ((Finset.card_le_card r).trans
      (Finset.card_le_two.trans (by decide)))

theorem within {u v : Place V} (h : offers G p u v ∨ offers G p v u) :
    v ∈ arms G p u := by
  cases u with
  | inl x =>
    rw [arms,Finset.mem_image]
    simp only [mem_neighborFinset]
    exact h.elim (fun a => ((slot_iff x v).1.mp a).2) (fun a => ((slot_iff x v).2.mp a).2)
  | inr e =>
    cases v with
    | inr _ => exact (h.elim id id : False).elim
    | inl i =>
      have t : ∃ j, G.Adj i j ∧ p i = p j ∧ s(i,j) = e := h.elim And.right And.right
      obtain ⟨j,_,_,rfl⟩ := t
      exact Finset.mem_image.mpr ⟨i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,Sym2.mem_mk_left _ _⟩,rfl⟩

theorem choose (reg : Regular G) (p : V → F2) : ∃ f, Palette (offers G p) 3 f :=
  paint _ (fun u => (Finset.card_le_card
    (fun _ h => within (.inl (row_mem.mp h)))).trans (cap reg p u))
    (fun u => (Finset.card_le_card
    (fun _ h => within (.inr (col_mem.mp h)))).trans (cap reg p u))

end Sheets

end
end FourColor.Augment.Local.Port.Height
