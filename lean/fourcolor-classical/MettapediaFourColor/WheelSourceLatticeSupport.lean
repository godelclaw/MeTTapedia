import MettapediaFourColor.FlatSourceStarCoordinates
import MettapediaFourColor.FlatSourcePorts
import MettapediaFourColor.SourceDevelopmentBoundary
import MettapediaFourColor.WheelLatticeWidth
import MettapediaFourColor.CoreWheelEntry

/-!
# The actual six-wheel and hats supply a wide developed image

The original cyclic stars read the petal and hat vectors. No injectivity
of the full coordinate map or independent boundary choices are required.
-/
namespace FourColor.WheelSourceLatticeSupport

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open EvenWheelBoundaryReading (Index)

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (geometry : WheelGeometricDomain.Data rotation) (d : G.Dart) (degree : G.degree d.fst = 6)
  (profile : ∀ i : Index 1, G.degree (EvenWheelBoundaryReading.petal rotation d i) = 6)
  (inside : V → Prop) (flat : ∀ v, inside v → G.degree v = 6)
  (hub : inside d.fst)
  (petals : ∀ i : Index 1, inside (EvenWheelBoundaryReading.petal rotation d i))
  (hats : ∀ i : Index 1, inside (CoreWheelEntry.hat rotation geometry d degree profile i))
  (a : {v // inside v} → ZMod 6) (point : {v // inside v} → ℤ × ℤ)
  (aligned : ∀ (e : G.Dart) (first : inside e.fst) (last : inside e.snd),
    FlatSourceVectorForm.index rotation sphere inside flat a e.symm last =
      FlatSourceVectorForm.index rotation sphere inside flat a e first + 3)
  (derivative : ∀ (e : G.Dart) (first : inside e.fst) (last : inside e.snd),
    point ⟨e.snd, last⟩ - point ⟨e.fst, first⟩ =
      TriangularDirections.vector
        (FlatSourceVectorForm.index rotation sphere inside flat a e first))

local notation "b" => FlatSourceVectorForm.index rotation sphere inside flat a d hub

include derivative in
theorem petal_position (i : Index 1) :
    point ⟨EvenWheelBoundaryReading.petal rotation d i,petals i⟩ = point ⟨d.fst,hub⟩ +
      TriangularDirections.vector (b + (i.val : ZMod 6)) :=
  FlatSourceStarCoordinates.neighbour rotation sphere inside flat a point derivative d hub i.val
    (petals i)

include petals aligned derivative in
theorem hat_position (i : Index 1) :
    point ⟨CoreWheelEntry.hat rotation geometry d degree profile i,hats i⟩ =
      point ⟨d.fst,hub⟩ + (TriangularDirections.vector (b + (i.val : ZMod 6)) +
        TriangularDirections.vector (b + (i.val : ZMod 6) + 1)) := by
  let radial := WheelNeighborhood.around rotation d i.val
  let base := EvenWheelBoundaryReading.base rotation d geometry.cyclic degree geometry.triangular i
  have at_radial : inside radial.fst := by
    rw [WheelNeighborhood.around_fst]
    exact hub
  have radial_index := FlatSourceStarDirections.power rotation sphere inside flat a
    d hub i.val at_radial
  change FlatSourceVectorForm.index rotation sphere inside flat a radial at_radial =
    b + (i.val : ZMod 6) at radial_index
  have first_turn : rotation.vertexRotation base = radial.symm := by
    rw [EvenWheelBoundaryReading.first_turn]
    apply Dart.ext
    exact Prod.ext rfl (WheelNeighborhood.around_fst rotation d i.val).symm
  have at_turn : inside (rotation.vertexRotation base).fst := by
    rw [first_turn]
    exact petals i
  have turn := FlatSourceStarDirections.turn rotation sphere inside flat a base (petals i) at_turn
  change FlatSourceVectorForm.index rotation sphere inside flat a
      (rotation.vertexRotation base) at_turn =
    FlatSourceVectorForm.index rotation sphere inside flat a base (petals i) + 1 at turn
  have turned : FlatSourceVectorForm.index rotation sphere inside flat a radial.symm (petals i) =
      FlatSourceVectorForm.index rotation sphere inside flat a base (petals i) + 1 := by
    simpa only [first_turn] using turn
  have reversed := aligned radial at_radial (petals i)
  rw [radial_index] at reversed
  have base_index : FlatSourceVectorForm.index rotation sphere inside flat a base (petals i) =
      b + (i.val : ZMod 6) + 2 := by
    linear_combination reversed - turned
  have endpoint : (WheelNeighborhood.around rotation base 5).snd =
      CoreWheelEntry.hat rotation geometry d degree profile i := by
    have after := EvenWheelAttachmentReading.after rotation d geometry.cyclic degree
      geometry.triangular ∅ (CoreWheelEntry.empty_profile rotation d profile) i
    change CoreWheelEntry.point rotation geometry d degree i
      (G.degree (EvenWheelBoundaryReading.petal rotation d i) - 1) =
        CoreWheelEntry.hat rotation geometry d degree profile i at after
    rw [profile i] at after
    exact after
  have at_hat : inside (WheelNeighborhood.around rotation base 5).snd := endpoint.symm ▸ hats i
  have position := FlatSourceStarCoordinates.neighbour rotation sphere inside flat a point
    derivative base (petals i) 5 at_hat
  have actual_hat : (⟨(WheelNeighborhood.around rotation base 5).snd,at_hat⟩ :
      {v // inside v}) = ⟨CoreWheelEntry.hat rotation geometry d degree profile i,hats i⟩ :=
    Subtype.ext endpoint
  rw [congrArg point actual_hat,base_index] at position
  simp only [Nat.cast_ofNat] at position
  have base_vertex : (⟨base.fst,petals i⟩ : {v // inside v}) =
      ⟨EvenWheelBoundaryReading.petal rotation d i,petals i⟩ := by
    apply Subtype.ext
    rfl
  rw [congrArg point base_vertex,add_assoc (b + (i.val : ZMod 6)) 2 5] at position
  have wrap : (2 : ZMod 6) + 5 = 1 := by decide
  rw [wrap,petal_position rotation sphere d inside flat hub petals a point derivative i] at position
  simpa only [add_assoc] using position

include hub petals hats aligned derivative in
theorem wide : ∀ j : ZMod 6, 5 ≤
    ((SourceDevelopmentBoundary.support point).image (TriangularLatticeLines.line j)).card := by
  apply WheelLatticeWidth.wide (SourceDevelopmentBoundary.support point) (point ⟨d.fst,hub⟩)
  · exact Finset.mem_image.mpr ⟨⟨d.fst,hub⟩,Finset.mem_univ _,rfl⟩
  · intro j
    let i : Index 1 := j-b
    have index : b + (i.val : ZMod 6) = j := by
      change b + ((j-b : ZMod 6).val : ZMod 6) = j
      rw [ZMod.natCast_zmod_val]
      ring
    have present : point ⟨EvenWheelBoundaryReading.petal rotation d i,petals i⟩ ∈
        SourceDevelopmentBoundary.support point :=
      Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
    rw [petal_position rotation sphere d inside flat hub petals a point derivative i,
      index] at present
    exact present
  · intro j
    let i : Index 1 := j-b
    have index : b + (i.val : ZMod 6) = j := by
      change b + ((j-b : ZMod 6).val : ZMod 6) = j
      rw [ZMod.natCast_zmod_val]
      ring
    have present : point ⟨CoreWheelEntry.hat rotation geometry d degree profile i,hats i⟩ ∈
        SourceDevelopmentBoundary.support point :=
      Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
    rw [hat_position rotation sphere geometry d degree profile inside flat hub petals hats
      a point aligned derivative i,index] at present
    exact present

end
end FourColor.WheelSourceLatticeSupport
