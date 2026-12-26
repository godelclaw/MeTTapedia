import Mathlib.Algebra.Order.BigOperators.Group.Finset
import MettapediaFourColor.LocalPortSideSlots

/-!
# Two choices suffice on every remaining triangle

Count the available corners. They are distinct across triangles.
Each available link can account for at most two of them.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Corners
open SimpleGraph Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {U : Type} [Fintype U] [DecidableEq U] {H : SimpleGraph U}
  {x y z : U}

variable {C : Tile H → Finset U}

theorem doubled (sp : Sparse H) (fit : Fits C)
    (r : Finset (Tile H)) (wide : ∀ s ∈ r, 2 ≤ (C s).card) :
    r.card ≤ (r.biUnion (offers C)).card := by
  let L := r.biUnion (offers C)
  have dis : (r : Set (Tile H)).PairwiseDisjoint C := by
    intro i _ j _ ne
    exact Finset.disjoint_left.mpr fun _ a b => ne (same_tile sp (fit i a) (fit j b))
  have sub : r.biUnion C ⊆ L.biUnion id := by
    intro x h
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨slot i x,mem_biUnion.mpr
      ⟨i,hi,mem_image_of_mem _ hx⟩,at_slot.mpr (.inl rfl)⟩
  have large : r.card * 2 ≤ (r.biUnion C).card := by
    rw [card_biUnion dis]
    simpa only [sum_const,smul_eq_mul] using
      Finset.sum_le_sum (f := fun _ => 2) (g := fun i => (C i).card) wide
  have small : (L.biUnion id).card ≤ L.card * 2 := by
    apply card_biUnion_le.trans
    have le : ∀ c ∈ L, (id c).card ≤ 2 := by
      intro c hc
      obtain ⟨i,_,h⟩ := mem_biUnion.mp hc
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact size_slot sp (fit i hx)
    simpa only [sum_const,smul_eq_mul] using
      Finset.sum_le_sum (f := fun c : Finset U => (id c).card) (g := fun _ => 2) le
  have cmp := large.trans ((card_le_card sub).trans small)
  change r.card ≤ L.card
  omega

def Supported (C : Tile H → Finset U) : Prop :=
  (∀ s, (C s).Nonempty) ∧
  ∀ s t, s ≠ t → ∀ x ∈ C s, ∃ y ∈ C t, ¬ H.Adj x y

theorem private_slot (sp : Sparse H) (fit : Fits C) (ok : Supported C)
    {s t : Tile H} (ne : s ≠ t) (one : (C t).card = 1) :
    Disjoint (offers C s) (offers C t) := by
  apply Finset.disjoint_left.mpr
  intro l hs ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
  obtain ⟨y,hy,eq⟩ := mem_image.mp ht
  obtain ⟨z,hz,no⟩ := ok.2 s t ne x hx
  obtain ⟨u,hu⟩ := card_eq_one.mp one
  have same : y = z := by
    rw [hu,mem_singleton] at hy hz
    exact hy.trans hz.symm
  subst z
  exact no ((conflict sp ne (fit _ hx) (fit _ hy)).mp eq.symm)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Corners
