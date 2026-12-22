import Mettapedia.GraphTheory.FourColor.DodecahedronSource
import Mettapedia.GraphTheory.FourColor.TwoCellBoundaryChoice
import Mettapedia.GraphTheory.FourColor.DualTruncateForestCollapse
import Mettapedia.GraphTheory.FourColor.DualTruncateMapGeometry
import Mettapedia.GraphTheory.FourColor.CubicRotationByteCertificate

/-!
# A genuine exterior obstructing direct two-cell cycle reconstruction

The source is a dodecahedral map with its supplied spherical rotation.
Its dual-and-truncate target has 60 vertices. Selecting two adjacent source
vertices gives a ten-vertex patch, whose eight cut ports occur in the stated
perimeter order. The partial input is proper at every exterior target vertex;
its two selected source values are zero. There is no target colouring that
extends this exact exterior. Nevertheless the literal eight-cycle accepts
precisely the supplied eight-port word.

This refutes direct reconstruction fixing this exterior for this proposed
cycle replacement. It leaves exterior recolouring and other decompositions
available. The actual target has only pentagonal and hexagonal faces; no universal
coverage or recolouring impossibility follows from this fixed-exterior obstruction.
-/

namespace Mettapedia.GraphTheory.FourColor.TwoCellCycleObstruction

open CubicRotationByteCertificate DualTruncateColoring DualTruncateCornerSemantics
open DualTruncateOpenPatch DualTruncateForestCollapse
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24FaceOrbitPartitionBridge GoertzelV24OrbitFaceCurvatureBulk
open GoertzelV24TwoEdgeCutMinimality DualTruncateMapGeometry

noncomputable section

abbrev target := rotation source

theorem target_mapClass : BridgelessSphericalCubicMapData target :=
  mapClass_of source source_spherical source_connected source_rotationCyclic

/-- All actual target faces are pentagons or hexagons, derived from the
uniform face law rather than a target face table. -/
theorem target_face_lengths (d : source.D) :
    (target.faceOrbit (d,0)).card = 6 ∧
    (target.faceOrbit (d,1)).card = 6 ∧
    (target.faceOrbit (d,2)).card = 5 := by
  exact ⟨DualTruncateFaceGeometry.vertex_face_length source source_cubic source_rotationCyclic d,
    DualTruncateFaceGeometry.vertex_face_length_one source source_cubic source_rotationCyclic d,
    (DualTruncateFaceGeometry.faceOrbit_two_card source source_rotationCyclic d).trans
      (source_face_length d)⟩

def selected (v : Fin 20) : Prop := v.val < 2
def keep : source.D → Prop := vertexRegion source selected
instance : DecidablePred selected := by unfold selected; infer_instance
instance : DecidablePred keep := by unfold keep vertexRegion selected; infer_instance

def exteriorWord : ByteArray := ByteArray.mk #[0,0,2,3,1,2,1,2,1,3,2,1,3,1,3,1,2,3,2,1]
def exteriorColour (v : Fin 20) : Color :=
  if selected v then 0 else wordColour exteriorWord v.val
def base : Edge source → Color := edgeColour source exteriorColour

theorem simple_source : SimpleSource source := source_dart_unique
theorem separated : Separated source selected := by unfold Separated; decide +kernel

theorem forest : (graph.induce {v | selected v}).IsAcyclic := by
  apply SimpleGraph.IsAcyclic.of_card_le_two
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_subtype]
  change ((Finset.univ.filter selected).card : ℕ∞) ≤ 2
  have hc : (Finset.univ.filter selected).card = 2 := by decide +kernel
  rw [hc]
  exact le_rfl

theorem exterior_stars (d : source.D) (hd : ¬keep d) : Star source base d := by
  have h : (fun i : Fin 3 => base (target.edgeOf (d,i))) =
      (fun i => if i = 0 then exteriorColour (source.vertOf d) +
        exteriorColour (source.vertOf (source.alpha d))
      else if i = 1 then exteriorColour (source.vertOf (source.alpha d))
      else exteriorColour (source.vertOf d)) := by
    funext i
    fin_cases i
    · exact star_colour_zero source exteriorColour d
    · exact star_colour_one source exteriorColour d
    · exact star_colour_two source exteriorColour d
  unfold DualTruncateCornerSemantics.Star
  change (∀ i, (fun i : Fin 3 => base (target.edgeOf (d,i))) i ≠ 0) ∧
    Function.Injective (fun i : Fin 3 => base (target.edgeOf (d,i)))
  rw [h]
  clear h
  revert d
  decide +kernel

theorem paired : PairedExterior source selected base exteriorColour := by
  intro d _
  exact star_colour_two source exteriorColour d

def fibreEquiv :
    {t : target.EdgeColoring Color // target.IsTaitEdgeColoring t ∧
      Extends source keep base t} ≃ SourceFibre source selected exteriorColour :=
  extensionSourceEquiv source selected simple_source separated
    source_cubic source_rotationCyclic forest base exterior_stars exteriorColour paired

theorem no_source_choice : ¬Nonempty (SourceFibre source selected exteriorColour) := by
  rintro ⟨s⟩
  have neighbours0 : ∀ i : Fin 3,
      source.vertOf (source.alpha (0,i)) = (![1,10,19] i : Fin 20) := by decide +kernel
  have neighbours1 : ∀ i : Fin 3,
      source.vertOf (source.alpha (1,i)) = (![0,2,8] i : Fin 20) := by decide +kernel
  have h10 : s.val.colour 10 = blue := s.property 10 (by decide)
  have h19 : s.val.colour 19 = red := s.property 19 (by decide)
  have h2 : s.val.colour 2 = blue := s.property 2 (by decide)
  have h8 : s.val.colour 8 = red := s.property 8 (by decide)
  have h06 := s.val.proper (0,1)
  have h05 := s.val.proper (0,2)
  have h12 := s.val.proper (1,1)
  have h17 := s.val.proper (1,2)
  have h01 := s.val.proper (0,0)
  rw [neighbours0] at h06 h05 h01
  rw [neighbours1] at h12 h17
  change s.val.colour 0 ≠ s.val.colour 10 at h06
  change s.val.colour 0 ≠ s.val.colour 19 at h05
  change s.val.colour 1 ≠ s.val.colour 2 at h12
  change s.val.colour 1 ≠ s.val.colour 8 at h17
  change s.val.colour 0 ≠ s.val.colour 1 at h01
  rw [h10] at h06
  rw [h19] at h05
  rw [h2] at h12
  rw [h8] at h17
  exact TwoCellBoundaryChoice.equal_forced_colours blue red (by decide) (by decide)
    (by decide) ⟨s.val.colour 0,s.val.colour 1,s.val.nonzero 0,s.val.nonzero 1,
      h06,h05,h12,h17,h01⟩

/-- The rejection concerns every genuine target extension, not only a
particular reconstruction algorithm or a table of corner words. -/
theorem no_fixed_exterior_extension :
    ¬∃ t : target.EdgeColoring Color, target.IsTaitEdgeColoring t ∧
      Extends source keep base t := by
  rintro ⟨t,ht⟩
  exact no_source_choice ⟨fibreEquiv ⟨t,ht⟩⟩

def outerRing : Fin 10 → source.D :=
  ![(0,0),(1,1),(2,0),(1,2),(8,2),(1,0),(0,1),(10,2),(0,2),(19,2)]
def portRingIndex : Fin 8 → Fin 10 := ![1,2,3,4,6,7,8,9]
def boundaryOutside : Fin 8 → target.D :=
  ![((2,1),2),((6,2),1),((8,0),2),((9,0),1),
    ((10,0),2),((11,0),1),((19,0),2),((3,1),1)]

theorem outer_ring_injective : Function.Injective outerRing := by decide +kernel

theorem outer_ring_vertices (d : source.D) : keep d ↔ ∃ i, outerRing i = d := by
  revert d
  decide +kernel

theorem outer_ring_adjacent (i : Fin 10) :
    (rotationPrimalGraph target).Adj (outerRing i) (outerRing (i+1)) := by
  revert i
  change ∀ i : Fin 10, ∃ z : target.D,
    z.1 = outerRing i ∧ (target.alpha z).1 = outerRing (i+1)
  decide +kernel

/-- The patch is exactly the perimeter ten-cycle with its shared chord,
including both dart orientations of every internal edge. -/
theorem patch_internal_edges (z : target.D) :
    (keep z.1 ∧ keep (target.alpha z).1) ↔
      (∃ i : Fin 10,
        (z.1 = outerRing i ∧ (target.alpha z).1 = outerRing (i+1)) ∨
        (z.1 = outerRing (i+1) ∧ (target.alpha z).1 = outerRing i)) ∨
      (z.1 = outerRing 0 ∧ (target.alpha z).1 = outerRing 5) ∨
      (z.1 = outerRing 5 ∧ (target.alpha z).1 = outerRing 0) := by
  revert z
  decide +kernel

theorem ports_are_actual_cut (z : target.D) :
    (¬keep z.1 ∧ keep (target.alpha z).1) ↔ ∃ i, boundaryOutside i = z := by
  revert z
  decide +kernel

theorem boundary_injective : Function.Injective boundaryOutside := by decide +kernel

theorem ports_follow_ring (i : Fin 8) :
    (target.alpha (boundaryOutside i)).1 = outerRing (portRingIndex i) := by
  revert i
  decide +kernel

theorem boundary_colours :
    (fun i => base (target.edgeOf (boundaryOutside i))) =
      TwoCellBoundaryChoice.blockedWord blue red := by
  have h (d : source.D) (j : Fin 3) (hj : j ≠ 0) :
      base (target.edgeOf (d,j)) =
        if j = 1 then exteriorColour (source.vertOf (source.alpha d))
        else exteriorColour (source.vertOf d) := by
    fin_cases j
    · exact (hj rfl).elim
    · exact star_colour_one source exteriorColour d
    · exact star_colour_two source exteriorColour d
  have hz : ∀ i, (boundaryOutside i).2 ≠ 0 := by decide +kernel
  funext i
  change base (target.edgeOf ((boundaryOutside i).1,(boundaryOutside i).2)) = _
  rw [h _ _ (hz i)]
  clear h hz
  revert i
  decide +kernel

/-- The proposed literal cycle admits precisely this exterior's cut word. -/
theorem cycle_accepts_actual_boundary :
    (CycleCap.cap 8 (by decide)).AcceptsBoundaryWords Empty.elim
      (fun i => base (target.edgeOf (boundaryOutside i))) := by
  rw [boundary_colours]
  exact TwoCellBoundaryChoice.cycle_accepts blue red (by decide) (by decide) (by decide)

theorem target_vertices : Fintype.card source.D = 60 := by decide +kernel
theorem patch_vertices : (Finset.univ.filter keep).card = 10 := by decide +kernel
theorem exterior_vertices : (Finset.univ.filter (fun d => ¬keep d)).card = 50 := by
  decide +kernel

theorem nominal_vertex_loss :
    50 + Fintype.card (Fin 8) + 2 = Fintype.card source.D := by
  rw [target_vertices]
  decide +kernel

end
end Mettapedia.GraphTheory.FourColor.TwoCellCycleObstruction
