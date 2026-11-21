import MettapediaFourColor.FlatSourcePorts
import MettapediaFourColor.LatticeBoundarySupply
import Mettapedia.GraphTheory.FourColor.GraphShoreIncidenceCount

/-!
# Lattice-image exits inject into actual original source boundary darts

Choose one original vertex over each developed image point. Its actual
six-dart star supplies each requested direction. A missing image neighbour
forces that dart to leave the source region. Vertex injectivity of the
coordinate map is neither used nor assumed.
-/
namespace FourColor.SourceDevelopmentBoundary

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24RotationCutDartDecomposition

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (inside : V → Prop)
  (flat : ∀ v, inside v → G.degree v = 6) (a : {v // inside v} → ZMod 6)
  (point : {v // inside v} → ℤ × ℤ)

def support {W : Type} [Fintype W] (coordinates : W → ℤ × ℤ) : Finset (ℤ × ℤ) :=
  Finset.univ.image coordinates

def preimage {W : Type} [Fintype W] (coordinates : W → ℤ × ℤ)
    (p : {p // p ∈ support coordinates}) : W :=
  (Finset.mem_image.mp p.property).choose

theorem preimage_value {W : Type} [Fintype W] (coordinates : W → ℤ × ℤ)
    (p : {p // p ∈ support coordinates}) : coordinates (preimage coordinates p) = p.val :=
  (Finset.mem_image.mp p.property).choose_spec.2

variable (derivative : ∀ (d : G.Dart) (first : inside d.fst) (last : inside d.snd),
  point ⟨d.snd, last⟩ - point ⟨d.fst, first⟩ =
    TriangularDirections.vector (FlatSourceVectorForm.index rotation sphere inside flat a d first))

include derivative in
theorem port_leaves (e : {e // e ∈ LatticeBoundarySupply.exits (support point)}) :
    ¬inside (FlatSourcePorts.port rotation sphere inside flat a
      (preimage point ⟨e.val.1,((LatticeBoundarySupply.mem_exits _ _ _).mp e.property).1⟩)
      e.val.2).snd := by
  let p : {p // p ∈ support point} :=
    ⟨e.val.1,((LatticeBoundarySupply.mem_exits _ _ _).mp e.property).1⟩
  let v := preimage point p
  let d := FlatSourcePorts.port rotation sphere inside flat a v e.val.2
  have at_source := FlatSourcePorts.member rotation sphere inside flat a v e.val.2
  intro at_target
  have edge := derivative d at_source at_target
  have based : (⟨d.fst,at_source⟩ : {v // inside v}) = v :=
    Subtype.ext (FlatSourcePorts.source rotation sphere inside flat a v e.val.2)
  rw [congrArg point based,FlatSourcePorts.reading,preimage_value point p] at edge
  have position : point ⟨d.snd,at_target⟩ = e.val.1 + TriangularDirections.vector e.val.2 := by
    simpa only [p,add_comm] using sub_eq_iff_eq_add.mp edge
  have present : point ⟨d.snd,at_target⟩ ∈ support point :=
    Finset.mem_image.mpr ⟨⟨d.snd,at_target⟩,Finset.mem_univ _,rfl⟩
  rw [position] at present
  exact ((LatticeBoundarySupply.mem_exits _ _ _).mp e.property).2 present

def supply : {e // e ∈ LatticeBoundarySupply.exits (support point)} →
    BoundaryDart rotation.toRotationSystem inside := fun e =>
  let v := preimage point
    ⟨e.val.1,((LatticeBoundarySupply.mem_exits _ _ _).mp e.property).1⟩
  ⟨⟨FlatSourcePorts.port rotation sphere inside flat a v e.val.2,
    FlatSourcePorts.member rotation sphere inside flat a v e.val.2⟩,
    port_leaves rotation sphere inside flat a point derivative e⟩

theorem injective : Function.Injective (supply rotation sphere inside flat a point derivative) := by
  intro e f same
  let u := preimage point
    ⟨e.val.1,((LatticeBoundarySupply.mem_exits _ _ _).mp e.property).1⟩
  let v := preimage point
    ⟨f.val.1,((LatticeBoundarySupply.mem_exits _ _ _).mp f.property).1⟩
  have darts := congrArg (fun d => d.val.val) same
  change FlatSourcePorts.port rotation sphere inside flat a u e.val.2 =
    FlatSourcePorts.port rotation sphere inside flat a v f.val.2 at darts
  have ports : (u,e.val.2) = (v,f.val.2) :=
    FlatSourcePorts.injective rotation sphere inside flat a darts
  apply Subtype.ext
  apply Prod.ext
  · have positions := congrArg (fun p => point p.1) ports
    exact (preimage_value point _).symm.trans
      (positions.trans (preimage_value point _))
  · exact congrArg (fun p : {v // inside v} × ZMod 6 => p.2) ports

include derivative in
theorem count : (LatticeBoundarySupply.exits (support point)).card ≤
    Fintype.card (BoundaryDart rotation.toRotationSystem inside) := by
  have lower := Fintype.card_le_of_injective
    (supply rotation sphere inside flat a point derivative)
    (injective rotation sphere inside flat a point derivative)
  simpa only [Fintype.card_coe] using lower

end
end FourColor.SourceDevelopmentBoundary
