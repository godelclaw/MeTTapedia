import MettapediaFourColor.SourceClosedForm
import MettapediaFourColor.FlatStarConnection
import MettapediaFourColor.TriangularFaceCurl
import MettapediaFourColor.EulerianSimpleColouring
import MettapediaFourColor.GraphWalkIntegral

/-!
# Source geometry supplies zero direction holonomy on flat simple loops

Every loop filling stays in the original degree-six region. Local triangular
flatness and the signed Stokes theorem therefore give zero ZMod 6 integral.
No common phase, plane chart or favourable boundary colouring is assumed.
-/
namespace FourColor.FlatSourceLoop

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24PlanarBondBoundaryOrder EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (inside : V → Prop) (outside : (G.induce {v | ¬ inside v}).Connected)
  (flat : ∀ v, inside v → G.degree v = 6)

local notation "R" => rotation.toRotationSystem

include flat in
theorem native_flat (v : V) (member : inside v) : degree R v = 6 :=
  (EulerianSimpleColouring.degree G rotation v).trans (flat v member)

def direction (d : G.Dart) : ZMod 6 :=
  FlatStarConnection.connection R (ofSimple rotation sphere) inside
    (native_flat rotation inside flat) d

include sphere outside in
theorem simple_loop {v : V} (p : G.Walk v v) (cycle : p.IsCycle)
    (supported : ∀ u, u ∈ p.support → inside u) :
    CycleFaceStokes.integral (direction rotation sphere inside flat) p = 0 := by
  apply SourceClosedForm.simple_cycle rotation sphere inside outside
    (direction rotation sphere inside flat)
  · exact FlatStarConnection.connection_reverse R (ofSimple rotation sphere) inside
      (native_flat rotation inside flat)
  · intro f pure
    obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq R f
    rw [TriangularFaceCurl.curl R (ofSimple rotation sphere)]
    have member (e : G.Dart) (face : dartOrbitFace R e = dartOrbitFace R d) : inside e.fst :=
      (mem_orbitFacesAllOnSide_iff R inside _).mp pure e
        ((mem_orbitFaceDarts_iff R _ e).mpr face)
    exact FlatStarConnection.connection_face R (ofSimple rotation sphere) inside
      (native_flat rotation inside flat) d (member d rfl)
      (member ((R).phi d) (dartOrbitFace_phi_eq R d))
      (member ((R).phi ((R).phi d))
        ((dartOrbitFace_phi_eq R ((R).phi d)).trans (dartOrbitFace_phi_eq R d)))
  · exact cycle
  · exact supported

include sphere outside in
theorem closed_walk {v : V} (p : G.Walk v v)
    (supported : ∀ u, u ∈ p.support → inside u) :
    CycleFaceStokes.integral (direction rotation sphere inside flat) p = 0 := by
  apply GraphWalkIntegral.closed_of_simple (direction rotation sphere inside flat)
    (FlatStarConnection.connection_reverse R (ofSimple rotation sphere) inside
      (native_flat rotation inside flat)) inside
  · intro u q cycle support
    exact simple_loop rotation sphere inside outside flat q cycle support
  · exact supported

end
end FourColor.FlatSourceLoop
