import MettapediaFourColor.IntrinsicEulerianPieces
import MettapediaFourColor.InducedSphericalRotation
import Mettapedia.GraphTheory.FourColor.GoertzelV24SimpleGraphRotationIsoTransport
import Mettapedia.GraphTheory.FourColor.GoertzelV24OrderedCutFaceReturnProfile

/-!
# Exact transport of intrinsic spherical pieces

Graph isomorphisms transport the literal dart rotations, sphere Euler
identity, triangular faces and degree parity. In particular, recognizing
an induced copy of a geometric piece does not require a new certificate.
-/

namespace FourColor.SphericalGraphIsomorphism

open Mettapedia.GraphTheory.FourColor
open GoertzelV24SimpleGraphRotationIsoTransport GoertzelV24OrderedCutFaceReturnProfile
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} {H : SimpleGraph W} (iso : G ≃g H)
  (rotation : SimpleGraphDartRotation.Data G)

def faceEquiv : OrbitFace rotation.toRotationSystem ≃
    OrbitFace (transportData iso rotation).toRotationSystem :=
  Quotient.congr (dartEquiv iso) (fun a b => by
    rw [transportData_phi_eq_permCongr]
    exact (permCongr_sameCycle_iff (dartEquiv iso) rotation.toRotationSystem.phi a b).symm)

theorem sphere (original : SphericalSixStarSupply.Sphere G rotation) :
    SphericalSixStarSupply.Sphere H (transportData iso rotation) := by
  let old := EulerianSphere.ofSimple rotation original
  have cyclic : VertexRotationCyclic (transportData iso rotation).toRotationSystem := by
    intro a b same
    obtain ⟨x,rfl⟩ := (dartEquiv iso).surjective a
    obtain ⟨y,rfl⟩ := (dartEquiv iso).surjective b
    change ((dartEquiv iso).permCongr rotation.vertexRotation).SameCycle _ _
    apply (permCongr_sameCycle_iff (dartEquiv iso) rotation.vertexRotation x y).mpr
    exact old.cyclic x y (iso.injective same)
  refine ⟨(iso.connected_iff).mp original.connected,
    InducedSphericalRotation.vertexwise_of_cyclic _ _ cyclic,?_,?_⟩
  · have vertices := Fintype.card_congr iso.toEquiv
    have edges := Fintype.card_congr iso.mapEdgeSet
    have faces := Fintype.card_congr (faceEquiv iso rotation)
    have balance := original.euler
    omega
  · apply EulerianDartGeometry.triangles_of_cube
    intro dart
    obtain ⟨d,rfl⟩ := (dartEquiv iso).surjective dart
    rw [transportData_phi_apply,transportData_phi_apply,transportData_phi_apply]
    exact congrArg (dartEquiv iso) (EulerianDartGeometry.triangular _ old d)

include iso in
theorem even (parity : ∀ v, Even (G.degree v)) : ∀ w, Even (H.degree w) := by
  intro w
  obtain ⟨v,rfl⟩ := iso.surjective w
  rw [iso.degree_eq]
  exact parity v

theorem induced_base {s : Finset W} (copy : G ≃g H.induce (s : Set W))
    (original : SphericalSixStarSupply.Sphere G rotation)
    (parity : ∀ v, Even (G.degree v)) : IntrinsicEulerianPieces.Base H s :=
  Or.inr ⟨transportData copy rotation,sphere copy rotation original,even copy parity⟩

def toUniv : G ≃g G.induce (↑(Finset.univ : Finset V) : Set V) where
  toFun v := ⟨v,Finset.mem_univ v⟩
  invFun v := v.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem base_univ (original : SphericalSixStarSupply.Sphere G rotation)
    (parity : ∀ v, Even (G.degree v)) : IntrinsicEulerianPieces.Base G Finset.univ :=
  induced_base rotation (toUniv (G := G)) original parity

end
end FourColor.SphericalGraphIsomorphism
