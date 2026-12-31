import MettapediaFourColor.LocalPortPushHall
import MettapediaFourColor.LocalCrossBypass

/-!
# A four-colour interface for a directed crossing

A recorded pair (a,b) forbids one assignment of a new label to a.
Hall's marriage theorem gives the exact obstruction to making all
assignments simultaneously. The earlier cut theorem gives
a rectangle with row and column sizes adding to five. With only one
possible diagonal entry these sets are complements away from its index.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}

namespace Moment

variable {H : SimpleGraph (Face D)}

namespace Bypass
open Sign.Net.Crossing
open Finset
abbrev Matrix := Ink → Ink → Prop
def Align (M : Matrix) := ∃ σ : Equiv.Perm Ink, ∀ i, ¬ M i (σ i)
abbrev Rectangle := Push.Block

theorem hall (M : Matrix) : Align M ↔ ¬ Rectangle M := Push.align M

def OneLoop (M : Matrix) (c : Ink) := ∀ i, M i i → i = c

theorem partition {M : Matrix} {c : Ink} (diag : OneLoop M c) :
    Rectangle M ↔
      ∃ S : Finset Ink, c ∈ S ∧ ∀ i ∈ S, ∀ j : Ink, j = c ∨ j ∉ S → M i j := by
  have size : Fintype.card Ink = 4 := by decide
  constructor
  · rintro ⟨s,t,n,r⟩
    have sub : s ∩ t ⊆ {c} := by
      intro i hi
      obtain ⟨a,b⟩ := mem_inter.mp hi
      exact mem_singleton.mpr (diag _ (r _ a _ b))
    have b := card_le_card sub
    rw [card_singleton] at b
    have l := card_le_univ (s ∪ t)
    have m := card_union_add_card_inter s t
    have hu := eq_univ_of_card (s := s ∪ t) (by omega)
    have mem : c ∈ s ∩ t := by
      obtain ⟨x,h⟩ := card_pos.mp (show 0 < (s ∩ t).card by omega)
      exact (mem_singleton.mp (sub h)) ▸ h
    obtain ⟨a,d⟩ := mem_inter.mp mem
    refine ⟨s,a,fun i hi j hj => r i hi j ?_⟩
    rcases hj with rfl|outside
    · exact d
    exact (mem_union.mp (show j ∈ s ∪ t by simp [hu])).resolve_left outside
  rintro ⟨s,mem,r⟩
  refine ⟨s,Insert.insert c sᶜ,?_,fun i hi j hj => r i hi j ?_⟩
  · have := card_le_univ s
    rw [card_insert_of_notMem (by simpa using mem),card_compl,size]
    omega
  simpa only [mem_insert,mem_compl] using hj

end Bypass
end Moment
end
end FourColor.Augment.Local.Port.Dual
