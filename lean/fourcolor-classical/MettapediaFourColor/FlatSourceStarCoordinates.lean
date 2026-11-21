import MettapediaFourColor.FlatSourceStarDirections
import MettapediaFourColor.WheelNeighborhood

/-! Reading developed neighbours from the complete actual source star. -/
namespace FourColor.FlatSourceStarCoordinates

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (inside : V → Prop)
  (flat : ∀ v, inside v → G.degree v = 6) (a : {v // inside v} → ZMod 6)
  (point : {v // inside v} → ℤ × ℤ)
  (derivative : ∀ (d : G.Dart) (first : inside d.fst) (last : inside d.snd),
    point ⟨d.snd, last⟩ - point ⟨d.fst, first⟩ =
      TriangularDirections.vector
        (FlatSourceVectorForm.index rotation sphere inside flat a d first))

include derivative in
theorem neighbour (d : G.Dart) (member : inside d.fst) (k : ℕ)
    (last : inside (WheelNeighborhood.around rotation d k).snd) :
    point ⟨(WheelNeighborhood.around rotation d k).snd,last⟩ = point ⟨d.fst,member⟩ +
      TriangularDirections.vector
        (FlatSourceVectorForm.index rotation sphere inside flat a d member + k) := by
  have based := WheelNeighborhood.around_fst rotation d k
  have at_source : inside (WheelNeighborhood.around rotation d k).fst := based.symm ▸ member
  have edge := derivative (WheelNeighborhood.around rotation d k) at_source last
  have source : (⟨(WheelNeighborhood.around rotation d k).fst,at_source⟩ :
      {v // inside v}) = ⟨d.fst,member⟩ := Subtype.ext based
  have direction :=
    FlatSourceStarDirections.power rotation sphere inside flat a d member k at_source
  change FlatSourceVectorForm.index rotation sphere inside flat a
    (WheelNeighborhood.around rotation d k) at_source =
      FlatSourceVectorForm.index rotation sphere inside flat a d member + k at direction
  rw [congrArg point source,direction] at edge
  simpa only [add_comm] using sub_eq_iff_eq_add.mp edge

end
end FourColor.FlatSourceStarCoordinates
