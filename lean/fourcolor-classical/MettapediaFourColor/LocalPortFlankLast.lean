import MettapediaFourColor.LocalPortFlankSeparate
import MettapediaFourColor.LocalPortFlankPairs

/-!
# Pairwise success with no joint colouring at any depth
-/
namespace FourColor.Augment.Local.Port.Dual.Flank
open SimpleGraph Mettapedia.GraphTheory.FourColor
open Moment.Chamber.Layer.Batch
noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open FiniteAntiprism
open Crown (ink)

attribute [local instance] Classical.propDecidable

/-- Three distinct spokes at a vertex of the icosahedron. The input
fields have exactly the indicated defects. All exchanges are unrestricted
single-component moves in their respective exteriors. -/
theorem obstruction :
    SphericalSixStarSupply.Sphere full (rotation 0) ∧
    (∀ v, 5 ≤ full.degree v) ∧
    Function.Injective (fun i => top (pos i)) ∧
    (∀ i, full.Adj north (top (pos i)) ∧ Vertex.Proper (gap (pos i)) (start i) ∧
      start i north = start i (top (pos i))) ∧
    pair 0 1 ∧ pair 0 2 ∧ pair 1 2 ∧
    ¬ ∃ q, Vertex.Proper full q ∧ ∀ i, reaches i q := by
  refine ⟨sphere 0,minimum_five 0,?_,fun i => ⟨(spoke _).symm,initial i,defect i⟩,
    link01,link02,link12,?_⟩
  · intro i j h
    exact Fin.ext (congrArg (Fin.val (n := 5)) (congrArg Prod.snd (Sum.inl.inj h)))
  · rintro ⟨q,hp,all⟩
    exact separate q hp all

end
end FourColor.Augment.Local.Port.Dual.Flank
