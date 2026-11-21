import MettapediaFourColor.SourceConnectedFibres
import Mathlib.Data.Fintype.EquivFin

/-!
# An unchanged exterior degree forces a unique original core neighbour

The original neighbour map is surjective at every singleton exterior
fibre. If its degree is unchanged, it is bijective. Thus a native
six-valent boundary vertex in a source of maximum degree six has exactly
one original neighbour in the contracted region.
-/
namespace FourColor.SourceDegreeFibre
open SimpleGraph

noncomputable section
attribute [local instance] Classical.propDecidable
variable {V W : Type*} (G : SimpleGraph V)
  (q : V → W) (core : W) (single : SourceConnectedFibres.SingleCore q core)
  (u : V) (away : q u ≠ core)

def neighbours : G.neighborSet u → (G.map q).neighborSet (q u) := fun v => ⟨q v,by
  apply map_adj_apply' v.property
  intro same
  rcases single u v same with equal | atCore
  · exact v.property.ne equal
  · exact away atCore⟩

theorem onto : Function.Surjective (neighbours G q core single u away) := by
  rintro ⟨v,edge⟩
  obtain ⟨_,a,b,adjacent,atA,atB⟩ := edge
  have same : a = u := by
    rcases single a u atA with same | atCore
    · exact same
    · exact (away (atA.symm.trans atCore)).elim
  subst a
  exact ⟨⟨b,adjacent⟩,Subtype.ext atB⟩

variable [Fintype W] [G.LocallyFinite]

include core single away in
theorem degree_le : (G.map q).degree (q u) ≤ G.degree u := by
  have bound := Fintype.card_le_of_surjective _ (onto G q core single u away)
  simpa only [card_neighborSet_eq_degree] using bound

theorem injective_of_equal_degree (equal : (G.map q).degree (q u) = G.degree u) :
    Function.Injective (neighbours G q core single u away) := by
  apply (Fintype.bijective_iff_surjective_and_card
    (neighbours G q core single u away)).mpr ?_ |>.injective
  exact ⟨onto G q core single u away,by
    simpa only [card_neighborSet_eq_degree] using equal.symm⟩

include single away in
theorem unique_core_neighbour (equal : (G.map q).degree (q u) = G.degree u)
    (near : (G.map q).Adj (q u) core) : ∃! v, G.Adj u v ∧ q v = core := by
  obtain ⟨v,atCore⟩ := onto G q core single u away ⟨core,near⟩
  refine ⟨v.val,⟨v.property,congrArg Subtype.val atCore⟩,?_⟩
  rintro w ⟨edge,label⟩
  have same : (neighbours G q core single u away) ⟨w,edge⟩ =
      (neighbours G q core single u away) v :=
    Subtype.ext (label.trans (congrArg Subtype.val atCore).symm)
  exact congrArg Subtype.val (injective_of_equal_degree G q core single u away equal same)

include single away in
theorem native_six (upper : G.degree u ≤ 6) (six : (G.map q).degree (q u) = 6)
    (near : (G.map q).Adj (q u) core) :
    G.degree u = 6 ∧ ∃! v, G.Adj u v ∧ q v = core := by
  have bound := degree_le G q core single u away
  have equal : (G.map q).degree (q u) = G.degree u := by omega
  exact ⟨by omega,unique_core_neighbour G q core single u away equal near⟩

end
end FourColor.SourceDegreeFibre
