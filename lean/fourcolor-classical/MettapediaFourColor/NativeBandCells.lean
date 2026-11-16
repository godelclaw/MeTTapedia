import MettapediaFourColor.BandStarGeometry
import MettapediaFourColor.CyclicCoreStars

/-!
# Native triangular cells supply complete band stars

The two oriented triangular cells in each column determine six consecutive
corners at every interior vertex. Native cyclicity then supplies the whole
ambient star, excluding unlisted edges and deriving its degree six.
-/
namespace FourColor.NativeBandCells
open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap CylinderDarts BandStarGeometry

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V I : Type*} [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] (G : SimpleGraph V) (rotation : Data G)
  (c : Perm I) (k : ℕ)

structure Cells where
  hom : CyclicBandFold.graph c k →g G
  injective : Function.Injective hom
  lower : ∀ r : Band k, ∀ i, Corner rotation
    (hom (CylinderDarts.lower r,c i)) (hom (upper r,i)) (hom (CylinderDarts.lower r,i))
  upper : ∀ r : Band k, ∀ i, Corner rotation
    (hom (CylinderDarts.lower r,c i)) (hom (CylinderDarts.upper r,c i))
      (hom (CylinderDarts.upper r,i))

namespace Cells
variable {G rotation c k} (s : Cells G rotation c k)
  (tri : Triangular rotation) (r : Fin k) (i : I)

include tri in
theorem corners (j : Fin 6) : Corner rotation (s.hom (middle k r,i))
    (s.hom (neighbour c k r i j)) (s.hom (neighbour c k r i (j+1))) := by
  let down : Band k := r.castSucc
  let up : Band k := r.succ
  have ul : CylinderDarts.lower up = middle k r := Fin.ext rfl
  have uu : CylinderDarts.upper up = above k r := Fin.ext rfl
  have dl : CylinderDarts.lower down = below k r := Fin.ext rfl
  have du : CylinderDarts.upper down = middle k r := Fin.ext rfl
  fin_cases j <;> simp only [Fin.reduceAdd,neighbour]
  · exact ((s.lower up i).rotate rotation tri).rotate rotation tri
  · change Corner rotation (s.hom (middle k r,i))
      (s.hom (above k r,i)) (s.hom (above k r,c.symm i))
    simpa only [c.apply_symm_apply,ul,uu] using s.upper up (c.symm i)
  · change Corner rotation (s.hom (middle k r,i))
      (s.hom (above k r,c.symm i)) (s.hom (middle k r,c.symm i))
    simpa only [c.apply_symm_apply,ul,uu] using s.lower up (c.symm i)
  · change Corner rotation (s.hom (middle k r,i))
      (s.hom (middle k r,c.symm i)) (s.hom (below k r,i))
    simpa only [c.apply_symm_apply,dl,du] using
      (s.upper down (c.symm i)).rotate rotation tri
  · exact (s.lower down i).rotate rotation tri
  · exact ((s.upper down i).rotate rotation tri).rotate rotation tri

include tri in
theorem star (cyclic : rotation.IsVertexwiseCyclic) (noFixed : ∀ i, c i ≠ i)
    (v : V) (edge : G.Adj (s.hom (middle k r,i)) v) :
    ∃ j : Fin 6, s.hom (neighbour c k r i j) = v := by
  obtain ⟨q,equal,adj⟩ := CyclicCoreStars.covers rotation cyclic s.hom (middle k r,i)
    ⟨neighbour c k r i 0,adjacent c k noFixed r i 0⟩ (by
      intro q edge
      obtain ⟨j,rfl⟩ := complete c k r i q edge
      exact ⟨neighbour c k r i (j+1),adjacent c k noFixed r i (j+1),s.corners tri r i j⟩) v edge
  obtain ⟨j,rfl⟩ := complete c k r i q adj
  exact ⟨j,equal⟩

include tri in
theorem degree (cyclic : rotation.IsVertexwiseCyclic)
    (noFixed : ∀ i, c i ≠ i) (noDouble : ∀ i, c (c i) ≠ i) :
    G.degree (s.hom (middle k r,i)) = 6 := by
  let f : Fin 6 → G.neighborSet (s.hom (middle k r,i)) :=
    fun j => ⟨s.hom (neighbour c k r i j),s.hom.map_rel (adjacent c k noFixed r i j)⟩
  have bijective : Function.Bijective f := by
    constructor
    · intro a b equal
      exact BandStarGeometry.injective c k noFixed noDouble r i
        (s.injective (congrArg Subtype.val equal))
    · intro v
      obtain ⟨j,equal⟩ := s.star tri r i cyclic noFixed v.val v.property
      exact ⟨j,Subtype.ext equal⟩
  have count := Fintype.card_of_bijective bijective
  simpa only [Fintype.card_fin,SimpleGraph.card_neighborSet_eq_degree] using count.symm

end Cells
end
end FourColor.NativeBandCells
