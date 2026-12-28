import MettapediaFourColor.LocalPortFloodExteriorField
import MettapediaFourColor.LocalPortFloodPressure

/-!
# Supplying an exterior by deleting a low neighbour of a large vertex
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable [H.LocallyFinite] [Fintype W] {Y X U : Finset W}

/-- The witness need only be proper away from the deleted low neighbour.
The colour assigned to that neighbour carries no constraint. -/
def EraseLow (H : SimpleGraph W) [H.LocallyFinite] :=
  ∀ ⦃a i⦄, 7 ≤ H.degree a → H.Adj a i → H.degree i ≤ 6 →
    ∃ p : W → Ink, ∀ ⦃x y⦄, H.Adj x y → x ≠ i → y ≠ i → p x ≠ p y

omit [Fintype W] [H.LocallyFinite] in
/-- Keep the failure of colouring when discarding an exposed vertex. -/
theorem field_core (pl : Disks H) (fail : ¬ FieldOn H Y) :
    ∃ U ⊆ Y, U.Nonempty ∧ Stalled H ∅ U ∧ ¬ FieldOn H U := by
  classical
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    by_cases h : ∃ i ∈ Y, Exits H ∅ Y i
    · obtain ⟨i,m,e⟩ := h
      have link : Linked H ∅ := fun _ _ _ _ k => False.elim k
      obtain ⟨U,sub,k⟩ := ih _ (Finset.erase_ssubset m) (by
        rintro ⟨p,hp⟩
        have hh : Holds H ∅ (Y.erase i) p := ⟨hp,fun _ _ z => False.elim z⟩
        obtain ⟨q,hq⟩ := restore pl link (show i ∉ (∅ : Set W) from id) e hh
        exact fail ⟨q,hq.1⟩)
      exact ⟨U,sub.trans (Finset.erase_subset _ _),k⟩
    refine ⟨Y,Finset.Subset.refl _,?_,fun i m _ e => h ⟨i,m,e⟩,fail⟩
    by_contra empty
    exact fail ⟨fun _ => 0,fun _ _ _ m => (empty ⟨_,m⟩).elim⟩

theorem CrowdedOn.three [DecidableEq W] (h : CrowdedOn H Y) :
    3 ≤ (Y ∩ LargeFaces H).card := by
  classical
  obtain ⟨X,sub,⟨a,m⟩,z⟩ := h
  obtain ⟨b,c,bc,p,q⟩ := (z a m).2.2
  have large {i} (k : i ∈ X) : i ∈ Y ∩ LargeFaces H :=
    Finset.mem_inter.mpr ⟨sub k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,(z _ k).1⟩⟩
  have le : ({a,b,c} : Finset W) ⊆ Y ∩ LargeFaces H :=
    Finset.insert_subset (large m) (Finset.insert_subset (large p.1)
      (Finset.singleton_subset_iff.mpr (large q.1)))
  exact (Finset.card_eq_three.mpr ⟨a,b,c,p.2.1.symm,q.2.1.symm,bc,rfl⟩).ge.trans
    (Finset.card_le_card le)

end Flood
end
end FourColor.Augment.Local.Port.Height
