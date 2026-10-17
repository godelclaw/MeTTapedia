import Mettapedia.GraphTheory.FourColor.L0BlueClosingGeometry
import Mettapedia.GraphTheory.FourColor.PartialCubicDartNormalForm
import Mettapedia.GraphTheory.FourColor.CyclicFiveEightPortConnectivity

/-! # An exposed twelve-vertex blue closing core

The last vertex of the original path stays outside this core. All eight
candidate ports then leave the core, even when that last vertex has a
further attachment back to it. The source supplier derives the complete
geometric reading from the marked pentagons and canonical path colours.
-/

namespace Mettapedia.GraphTheory.FourColor.L0BlueClosingCore

open _root_.SimpleGraph SimpleGraphDartRotation PartialCubicDartSeparation
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24OrbitFaceTwoSided
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24OrbitFaceCyclicOrder NestedKempeRegionExchange
open L0RedClosingTrace

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

abbrev CoreVertex := Fin 12
abbrev CoreSlot := CoreVertex × Fin 3
def coreVertex : CoreVertex → Vertex := ![0,1,2,3,4,5,6,7,8,9,11,12]
def coreIndex : Vertex → Option CoreVertex :=
  ![some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,
    none,some 10,some 11]
def coreSlot (d : CoreSlot) : Slot := (coreVertex d.1,d.2)
def coreFlip (d : CoreSlot) : Option CoreSlot :=
  (flip (coreSlot d)).bind fun e => (coreIndex e.1).map fun v => (v,e.2)
def core : Diagram CoreVertex where
  rotate d := (d.1,d.2+1)
  flip := coreFlip
  flip_reverse := by decide +kernel

def port : Fin 8 → CoreSlot := ![(7,2),(6,2),(5,2),(3,2),(10,1),(11,2),(9,2),(8,0)]
private theorem port_open : ∀ p, core.flip (port p) = none := by decide +kernel
def portCoordinate : Fin 8 ≃ Realization.Unpaired (P := core) :=
  Equiv.ofBijective (fun p => ⟨port p,port_open p⟩) ⟨by
    have injective : Function.Injective port := by decide +kernel
    intro p q same
    exact injective (congrArg Subtype.val same), by
    rintro ⟨d,isOpen⟩
    have finite : ∀ d : CoreSlot, core.flip d = none → ∃ p, port p = d := by decide +kernel
    obtain ⟨p,same⟩ := finite d isOpen
    exact ⟨p,Subtype.ext same⟩⟩

private theorem core_vertex_injective : Function.Injective coreVertex := by decide +kernel
private theorem excludes_tip : ∀ v, coreVertex v ≠ 10 := by decide +kernel
private theorem core_flip : ∀ d e, core.flip d = some e →
    diagram.flip (coreSlot d) = some (coreSlot e) := by decide +kernel
private theorem core_cap_slot : ∀ (d : CoreSlot) (h : d.1.val < 8),
    coreSlot d = L0RedClosingSeparation.capSlot (⟨d.1.val,h⟩,d.2) := by decide +kernel
private theorem core_cap_open : ∀ (d : CoreSlot) (h : d.1.val < 8),
    core.flip d = none → L0RedClosingSeparation.cap.flip (⟨d.1.val,h⟩,d.2) = none := by
  decide +kernel
private theorem core_cap_vertex : ∀ (v : CoreVertex) (h : v.val < 8),
    coreVertex v = (⟨v.val,h⟩ : Fin 8).castLE (by decide) := by decide +kernel

private theorem internal_pair_cases : ∀ p q : Realization.Unpaired (P := core), p ≠ q →
    L0BlueClosingGeometry.colours (coreSlot p.val) ≠ L0BlueClosingGeometry.colours (coreSlot q.val) ∨
    (p.val.1.val < 8 ∧ q.val.1.val < 8) ∨
    core.pathCheck 1 p.val.1 q.val.1 = true ∨
    core.pathCheck 2 p.val.1 q.val.1 = true ∨
    core.pathCheck 3 p.val.1 q.val.1 = true := by
  rintro ⟨p,hp⟩ ⟨q,hq⟩ ne
  have finite : ∀ p q : CoreSlot, p ≠ q → core.flip p = none → core.flip q = none →
      L0BlueClosingGeometry.colours (coreSlot p) ≠ L0BlueClosingGeometry.colours (coreSlot q) ∨
      (p.1.val < 8 ∧ q.1.val < 8) ∨
      core.pathCheck 1 p.1 q.1 = true ∨ core.pathCheck 2 p.1 q.1 = true ∨
      core.pathCheck 3 p.1 q.1 = true := by decide +kernel
  exact finite p q (fun same => ne (Subtype.ext same)) hp hq

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (F : Realization diagram G)
local instance blueCoreEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

def coreRealization : Realization core G where
  vertex v := F.vertex (coreVertex v)
  dart d := F.dart (coreSlot d)
  fst d := F.fst _
  slots_injective v := F.slots_injective _
  slots_surjective v d same := F.slots_surjective _ d same
  rotation := F.rotation
  rotate_eq d := by simpa only [coreSlot,core,diagram,rotate] using F.rotate_eq (coreSlot d)
  flip_eq d e known := F.flip_eq _ _ (core_flip d e known)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem core_injective (injective : Function.Injective F.vertex) :
    Function.Injective (coreRealization F).vertex := injective.comp core_vertex_injective

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem tip_outside (injective : Function.Injective F.vertex) :
    ¬ (coreRealization F).imageSide (F.vertex 10) := by
  rintro ⟨v,same⟩
  exact excludes_tip v (injective same)

/-- Colour incompatibility, cap exposure and short paths exhaust every
possible unrecorded internal edge. No eight-port exposure is assumed. -/
theorem ports_exposed (paint : G.Dart → Color)
    (symmetric : ∀ d, paint d.symm = paint d)
    (read : ∀ d, paint (F.dart d) = L0BlueClosingGeometry.colours d)
    (triangles : Realization.TriangleFree (G := G))
    (squares : Realization.FourCycleFree (G := G))
    (regular : G.IsRegularOfDegree 3) (cyclic : CyclicallyFiveEdgeConnected G)
    (space : 11 ≤ Fintype.card V) (p : Realization.Unpaired (P := core)) :
    ¬ (coreRealization F).imageSide ((coreRealization F).dart p.val).snd := by
  have injective := L0BlueClosingGeometry.vertex_injective F paint read triangles squares
  intro inside
  obtain ⟨q,ne,mate⟩ := (coreRealization F).unpaired_mate (core_injective F injective) p inside
  rcases internal_pair_cases p q ne.symm with different | cap | short | short | short
  · apply different
    exact (read (coreSlot p.val)).symm.trans
      ((symmetric ((coreRealization F).dart p.val)).symm.trans
        ((congrArg paint mate).trans (read (coreSlot q.val))))
  · let cp : Realization.Unpaired (P := L0RedClosingSeparation.cap) :=
      ⟨(⟨p.val.1.val,cap.1⟩,p.val.2),core_cap_open p.val cap.1 p.property⟩
    have outside := L0RedClosingSeparation.cap_exposed F triangles squares regular cyclic space cp
    apply outside
    refine ⟨⟨q.val.1.val,cap.2⟩,?_⟩
    have dartSame : (L0RedClosingSeparation.capRealization F).dart cp.val =
        (coreRealization F).dart p.val :=
      congrArg F.dart (core_cap_slot p.val cap.1).symm
    have vertexSame : (L0RedClosingSeparation.capRealization F).vertex ⟨q.val.1.val,cap.2⟩ =
        (coreRealization F).vertex q.val.1 := by
      change F.vertex _ = F.vertex (coreVertex q.val.1)
      rw [core_cap_vertex q.val.1 cap.2]
    rw [dartSame]
    exact vertexSame.trans ((congrArg (fun d : G.Dart => d.fst) mate).trans
      ((coreRealization F).fst q.val)).symm
  · have no := (coreRealization F).unpaired_no_short_path (core_injective F injective)
      triangles squares p q mate
    exact Bool.noConfusion (no.1.symm.trans short)
  · have no := (coreRealization F).unpaired_no_short_path (core_injective F injective)
      triangles squares p q mate
    exact Bool.noConfusion (no.2.1.symm.trans short)
  · have no := (coreRealization F).unpaired_no_short_path (core_injective F injective)
      triangles squares p q mate
    exact Bool.noConfusion (no.2.2.symm.trans short)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem core_connected : (G.induce {v | (coreRealization F).imageSide v}).Connected := by
  apply (coreRealization F).image_connected 0
  intro v
  have finite : ∀ v : CoreVertex, ∃ n : Fin 6, core.pathCheck n.val 0 v = true := by decide +kernel
  obtain ⟨n,path⟩ := finite v
  exact ⟨n.val,core.pathCheck_sound path⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The blue matching never crosses this core. The conclusion uses actual
source darts, including any unrecorded attachments of other colours. -/
theorem blue_saturated (paint : G.Dart → Color)
    (symmetric : ∀ d, paint d.symm = paint d)
    (read : ∀ d, paint (F.dart d) = L0BlueClosingGeometry.colours d)
    (d : G.Dart) (blueRead : paint d = blue) :
    (coreRealization F).imageSide d.fst ↔ (coreRealization F).imageSide d.snd := by
  have step (d : G.Dart) (colour : paint d = blue)
      (inside : (coreRealization F).imageSide d.fst) :
      (coreRealization F).imageSide d.snd := by
    obtain ⟨v,atVertex⟩ := inside
    obtain ⟨s,same⟩ := (coreRealization F).slots_surjective v d atVertex.symm
    have expected : L0BlueClosingGeometry.colours (coreSlot (v,s)) = blue :=
      (read (coreSlot (v,s))).symm.trans ((congrArg paint same).trans colour)
    have finite : ∀ s : CoreSlot, L0BlueClosingGeometry.colours (coreSlot s) = blue →
        ∃ t, core.flip s = some t := by decide +kernel
    obtain ⟨t,known⟩ := finite (v,s) expected
    rw [← same]
    exact ⟨t.1,((coreRealization F).snd_of_flip known).symm⟩
  exact ⟨step d blueRead,step d.symm ((symmetric d).trans blueRead)⟩

variable (data : Data G) (root : G.Dart)
  (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem contains_blue : ∀ f : Fin 3 → Color,
    Function.Injective f → (∀ s, f s ≠ 0) → ∃ s, f s = blue := by
  unfold Function.Injective
  decide +kernel

include cubic

private theorem source_blue_dart (C : data.toRotationSystem.EdgeColoring Color)
    (tait : data.toRotationSystem.IsTaitEdgeColoring C)
    (regular : G.IsRegularOfDegree 3) (v : V) :
    ∃ d : G.Dart, d.fst = v ∧ C (data.toRotationSystem.edgeOf d) = blue := by
  obtain ⟨w,adjacent⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [regular v]; decide)
  let d : G.Dart := ⟨(v,w),adjacent⟩
  obtain ⟨s,colour⟩ := contains_blue (fun s => reading data d C (0,s))
    (L0RedClosingColours.reading_injective data d cubic C 0) (fun s => tait _)
  refine ⟨dart data d (0,s),?_,colour⟩
  have base : vertex data d 0 = v := by
    change (data.vertexRotation (data.vertexRotation d)).fst = v
    simp [data.vertexRotation_fst,d]
  exact (dart_fst data d (0,s)).trans base

/-- The derived core has a connected complement. Its closed blue matching
supplies a neighbour for every outside vertex; the eight-port cut bound
then excludes two complementary components. -/
theorem outside_connected (closing : Closings data root)
    (C : data.toRotationSystem.EdgeColoring Color)
    (tait : data.toRotationSystem.IsTaitEdgeColoring C)
    (profile : ∀ d, reading data root C d = L0BlueClosingGeometry.colours d)
    (triangles : Realization.TriangleFree (G := G))
    (squares : Realization.FourCycleFree (G := G))
    (regular : G.IsRegularOfDegree 3) (cyclic : CyclicallyFiveEdgeConnected G)
    (space : 17 ≤ Fintype.card V) :
    (G.induce {v | ¬(coreRealization (realization data root cubic closing)).imageSide v}).Connected := by
  classical
  let F := realization data root cubic closing
  let H := coreRealization F
  let paint := fun d : G.Dart => C (data.toRotationSystem.edgeOf d)
  have injective := L0BlueClosingGeometry.vertex_injective F paint profile triangles squares
  have count := H.card_imageSide (core_injective F injective)
  simp only [Fintype.card_fin] at count
  have bound := H.crossing_card_le
  have ports : Fintype.card (Realization.Unpaired (P := core)) = 8 :=
    (Fintype.card_congr portCoordinate).symm.trans (Fintype.card_fin 8)
  rw [ports] at bound
  have inside := CyclicFiveBoundary.hasCycle_of_boundary_card_lt_card_add_two
    regular H.imageSide (Fintype.card_pos_iff.mp (by omega)) (by omega)
  have partition := Fintype.card_subtype_compl H.imageSide
  apply CyclicFiveEightPortConnectivity.complement_connected regular cyclic H.imageSide inside bound
  · intro v outside
    obtain ⟨d,atVertex,colour⟩ := source_blue_dart data cubic C tait regular v
    refine ⟨d.snd,?_,?_⟩
    · intro reached
      have back := (blue_saturated F paint
        (fun d => congrArg C (data.toRotationSystem.edge_alpha d)) profile d colour).mpr reached
      exact outside (atVertex ▸ back)
    · exact atVertex ▸ d.adj
  · omega

/-- Actual marked pentagons, source colours and native girth supply the
injective core, every exposed port and its outside old-path tip. -/
theorem marked_pair_core (C : data.toRotationSystem.EdgeColoring Color)
    (tait : data.toRotationSystem.IsTaitEdgeColoring C)
    (component : (C.bicoloredSubgraph red blue).ConnectedComponent)
    (boundary : ∀ d, data.toRotationSystem.edgeOf d ∈ C.kempeComponentSet red blue component ↔
      Separates data.toRotationSystem (L0MarkedPentagonPair.faces data root) d)
    (regular : G.IsRegularOfDegree 3) (cyclic : CyclicallyFiveEdgeConnected G)
    (space : 17 ≤ Fintype.card V)
    (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (two : OrbitFacesTwoSided data.toRotationSystem) (connected : G.Connected)
    (rotation : VertexRotationCyclic data.toRotationSystem)
    (first : (data.toRotationSystem.faceOrbit (data.vertexRotation root)).card = 5)
    (second : (data.toRotationSystem.faceOrbit root).card = 5)
    (small : (data.toRotationSystem.faceOrbit (dart data root (2,0))).card = 5 ∨
      (data.toRotationSystem.faceOrbit (dart data root (2,0))).card = 6)
    (pathPort : reading data root C (1,1) = blue)
    (pathBlue : reading data root C (8,2) = blue)
    (pathRed : reading data root C (9,2) = red)
    (lastPort : reading data root C (10,1) = purple)
    (blueEdge : reading data root C (11,2) = blue) :
    ∃ closing : Closings data root,
      Function.Injective (vertex data root) ∧
      (∀ d, reading data root C d = L0BlueClosingGeometry.colours d) ∧
      (∀ p : Realization.Unpaired (P := core),
        ¬ (coreRealization (realization data root cubic closing)).imageSide
          ((coreRealization (realization data root cubic closing)).dart p.val).snd) ∧
      ¬ (coreRealization (realization data root cubic closing)).imageSide (vertex data root 10) ∧
      (G.induce {v | ¬(coreRealization (realization data root cubic closing)).imageSide v}).Connected := by
  have perimeter := L0RedClosingColours.marked_perimeter data root C component boundary
    two connected sphere rotation cyclic first second cubic pathPort
  obtain ⟨closing,_⟩ := L0RedClosingColours.supplied_closing data root cubic C tait
    first second small perimeter pathBlue pathRed
  have profile := L0BlueClosingGeometry.supplied_colours data root cubic C tait closing
    perimeter pathBlue pathRed lastPort blueEdge
  obtain ⟨triangles,squares⟩ := Realization.girth_of_cyclicallyFive data regular cyclic (by omega)
  let F := realization data root cubic closing
  let paint := fun d : G.Dart => C (data.toRotationSystem.edgeOf d)
  have injective := L0BlueClosingGeometry.vertex_injective F paint profile triangles squares
  exact ⟨closing,injective,profile,
    ports_exposed F paint (fun d => congrArg C (data.toRotationSystem.edge_alpha d))
      profile triangles squares regular cyclic (by omega),tip_outside F injective,
    outside_connected data root cubic closing C tait profile triangles squares regular cyclic space⟩

end
end Mettapedia.GraphTheory.FourColor.L0BlueClosingCore
