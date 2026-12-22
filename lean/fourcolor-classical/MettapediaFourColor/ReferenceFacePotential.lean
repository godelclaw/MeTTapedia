import MettapediaFourColor.ReferencePalette
import MettapediaFourColor.HypermapDictionary
import Mettapedia.GraphTheory.FourColor.RotationConservedFacePotential
import Mettapedia.GraphTheory.FourColor.GoertzelV24BridgelessFaceTwoSided
import FourColor.Coloring

/-! # Reconstructing reference face colours from physical edge differences

The hypermap convention is from Gonthier and Werner via Chris Emery.
Only the conserved field and the spherical rotation are needed here.
-/

namespace FourColor.SourceConstruction

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality GoertzelV24BridgelessFaceTwoSided
open GoertzelV24OrbitFaceTwoSided
open RotationConservedFacePotential

noncomputable section

universe u
variable {V E : Type u} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {RS : RotationSystem.{u,u,u} V E}

open Mettapedia.GraphTheory.Hypermap.Reference

/-- The exact reference hypermap on the original dart carrier. -/
def sourceMap (RS : RotationSystem.{u,u,u} V E) : Hypermap RS.D :=
  toReference (Mettapedia.GraphTheory.Hypermap.ofRotationSystem RS)

/-- A fixed identification of the four reference colours with the source palette. -/
def palette : Color ↪ Mettapedia.GraphTheory.FourColor.Color where
  toFun
    | .c0 => 0
    | .c1 => red
    | .c2 => blue
    | .c3 => purple
  inj' := by decide +kernel

@[simp] theorem palette_zero : palette 0 = 0 := rfl

/-- Conservation suffices even at a boundary vertex of degree greater than
three. Nonzero edge values give the reference proper-colouring condition. -/
theorem reference_colouring_of_conserved
    (ht : OrbitFacesTwoSided RS)
    (hd : (interiorDualGraph (orbitFaceBoundary RS)
      (Finset.univ : Finset (OrbitFace RS))).Connected)
    (hconnected : (rotationPrimalGraph RS).Connected)
    (heuler : (Fintype.card V : Int) - Fintype.card E +
      Fintype.card (OrbitFace RS) = 2)
    (c : E → Mettapedia.GraphTheory.FourColor.Color)
    (hconserved : Conserved RS c) (hc : ∀ e, c e ≠ 0) :
    ∃ k : RS.D → Color, (sourceMap RS).Coloring k ∧
      ∀ d, palette (k d + k (RS.alpha d)) = c (RS.edgeOf d) := by
  obtain ⟨p, hp⟩ := exists_facePotential RS ht hd hconnected heuler c hconserved
  let k : RS.D → Color := fun d => PhysicalKempeBoundary.palette.symm (p (dartOrbitFace RS d))
  have hdiff (d : RS.D) : palette (k d + k (RS.alpha d)) = c (RS.edgeOf d) := by
    change PhysicalKempeBoundary.paletteAdd (k d + k (RS.alpha d)) = _
    rw [map_add]
    simpa only [k, PhysicalKempeBoundary.paletteAdd, AddEquiv.coe_mk,
      Equiv.apply_symm_apply] using hp d
  refine ⟨k, ⟨?_, ?_⟩, hdiff⟩
  · intro d he
    apply hc (RS.edgeOf d)
    rw [← hdiff d]
    change k (RS.alpha d) = k d at he
    rw [he, Color.add_self, palette_zero]
  · intro d
    change PhysicalKempeBoundary.palette.symm (p (dartOrbitFace RS (RS.phi d))) = _
    rw [dartOrbitFace_phi_eq]

/-- The face potential reconstructs the complete supplied physical edge field. -/
theorem reference_colouring_of_tait
    (hclass : BridgelessSphericalCubicMapData RS)
    (c : RS.EdgeColoring Mettapedia.GraphTheory.FourColor.Color)
    (hc : RS.IsTaitEdgeColoring c) :
    ∃ k : RS.D → Color, (sourceMap RS).Coloring k ∧
      ∀ d, palette (k d + k (RS.alpha d)) = c (RS.edgeOf d) :=
  reference_colouring_of_conserved
    (GoertzelV24BridgelessFaceTwoSided.BridgelessSphericalCubicMapData.orbitFacesTwoSided RS hclass)
    (orbitFaceInteriorDual_connected RS hclass.spherical.cubic
      hclass.primalConnected hclass.vertexRotationCyclic)
    hclass.primalConnected hclass.spherical.euler c
    (conserved_of_tait RS hclass.spherical.cubic c hc) hc


end
end FourColor.SourceConstruction
