import Mettapedia.GraphTheory.FourColor.L0WiredCapTrace
import Mettapedia.GraphTheory.FourColor.PartialCubicDartBoundary
import Mettapedia.GraphTheory.FourColor.PartialCubicDartNormalForm
import Mettapedia.GraphTheory.FourColor.OpenTangleDartRecognition
import Mettapedia.GraphTheory.FourColor.OpenTangleVertexOccurrence
import Mettapedia.GraphTheory.FourColor.FullereneL0Geometry
import Mettapedia.GraphTheory.FourColor.GoertzelV24OrbitFaceCyclicOrder
import Mettapedia.GraphTheory.FourColor.OpenTangleLeftReindexGeometry

/-! # Recognizing the literal adjacent-pentagon core

Two pentagonal face periods determine the eight-vertex core before any
colouring is chosen. Its complete cubic stars and the two closing edges
give an actual partial-diagram realization. Short-cycle exclusion rules
out every vertex collision, and cyclic connectivity exposes its six ports.
-/
namespace Mettapedia.GraphTheory.FourColor.L0PentagonPairRecognition

open _root_.SimpleGraph SimpleGraphDartRotation PhysicalForkCodeFaces
open PartialCubicDartSeparation
open GoertzelV24FaceDualConnectedness GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24RotationCutDartDecomposition
open FullereneL0ColourContract FullereneL0Geometry

noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

abbrev Vertex := Fin 8
abbrev Slot := Vertex × Fin 3

def rotate (d : Slot) : Slot := (d.1,d.2+1)
def flip (d : Slot) : Option Slot :=
  ![![some (7,1),some (4,1),some (1,0)],
    ![some (0,2),some (2,0),none],
    ![some (1,1),some (3,0),none],
    ![some (2,1),some (4,0),none],
    ![some (3,1),some (0,1),some (5,0)],
    ![some (4,2),some (6,0),none],
    ![some (5,1),some (7,0),none],
    ![some (6,1),some (0,0),none]] d.1 d.2

def diagram : Diagram Vertex where
  rotate := rotate
  flip := flip
  flip_reverse := by decide +kernel

def traceSlot (d : Slot) : L0WiredCapTrace.Slot := (d.1.castLE (by decide),d.2)

theorem trace_rotate (d : Slot) : traceSlot (rotate d) = L0WiredCapTrace.rotate (traceSlot d) := rfl

def modelVertex : Fin 8 ≃ Vertex where
  toFun := ![1,0,7,6,5,4,3,2]
  invFun := ![1,0,7,6,5,4,3,2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def modelShift (v : Fin 8) : Fin 3 := if v=1 ∨ v=5 then 2 else 1

def modelSlots : (Fin 8 × Fin 3) ≃ Slot where
  toFun d := (modelVertex d.1,d.2+modelShift d.1)
  invFun d := (modelVertex.symm d.1,d.2-modelShift (modelVertex.symm d.1))
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def coordinates : NewD ≃ Slot := newCoords.trans modelSlots

theorem coordinates_vertex (d : NewD) : (coordinates d).1 = modelVertex (pentagons.vertOf d) := by
  revert d
  decide +kernel

theorem coordinates_rotate (d : NewD) : coordinates (pentagons.rho d) = rotate (coordinates d) := by
  revert d
  decide +kernel

theorem coordinates_internal (i : NewI) :
    flip (coordinates (.inl i)) = some (coordinates (.inl (pentagons.interiorAlpha i))) := by
  revert i
  decide +kernel

theorem coordinates_boundary (p : Fin 6) : flip (coordinates (.inr p)) = none := by
  revert p
  decide +kernel

def portCoordinate : Fin 6 ≃ Realization.Unpaired (P := diagram) where
  toFun p := ⟨coordinates (.inr p),coordinates_boundary p⟩
  invFun p := ![0,0,5,4,0,3,2,1] p.val.1
  left_inv := by decide +kernel
  right_inv := by
    rintro ⟨⟨v,s⟩,h⟩
    fin_cases v <;> fin_cases s <;> simp only [diagram,flip] at h
    all_goals first | contradiction | rfl

theorem six_ports : Fintype.card (Realization.Unpaired (P := diagram)) = 6 := by
  rw [← Fintype.card_congr portCoordinate]
  rfl

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (root : G.Dart)

def vertex (v : Vertex) : V := L0WiredCapTrace.vertex data root (v.castLE (by decide))
def dart (d : Slot) : G.Dart := L0WiredCapTrace.dart data root (traceSlot d)

def keep (v : V) : Prop := v ∈ Set.range (vertex data root)

def insideRoot : RetainedDart data.toRotationSystem (keep data root) :=
  ⟨dart data root (coordinates (.inr 0)),⟨(coordinates (.inr 0)).1,
    (L0WiredCapTrace.dart_fst data root (traceSlot (coordinates (.inr 0)))).symm⟩⟩

variable (cubic : Cubic3 data.toRotationSystem)
  (first : (data.toRotationSystem.phi ^ 5) (data.vertexRotation root) = data.vertexRotation root)
  (second : (data.toRotationSystem.phi ^ 5) root = root)

include cubic first second

theorem dart_flip (d e : Slot) (known : flip d = some e) :
    (dart data root d).symm = dart data root e := by
  obtain ⟨a,b⟩ := L0WiredCapTrace.pentagonal_closings data root cubic first second
  rcases d with ⟨v,s⟩
  fin_cases v <;> fin_cases s <;> simp only [flip] at known
  all_goals first | contradiction | cases Option.some.inj known
  all_goals first | exact a | exact b |
    exact (congrArg SimpleGraph.Dart.symm a).symm |
    exact (congrArg SimpleGraph.Dart.symm b).symm |
    simp [dart,traceSlot,L0WiredCapTrace.dart,L0WiredCapTrace.bases,L0WiredCapTrace.next,
      L0WiredCapTrace.rotation_cube data cubic]

def realization : Realization diagram G where
  vertex := vertex data root
  dart := dart data root
  fst d := L0WiredCapTrace.dart_fst data root (traceSlot d)
  slots_injective v := L0WiredCapTrace.dart_injective_at data root cubic (v.castLE (by decide))
  slots_surjective v d atVertex := L0WiredCapTrace.dart_surjective_at data root cubic _ d atVertex
  rotation := data.vertexRotation
  rotate_eq d := L0WiredCapTrace.dart_rotate data root cubic (traceSlot d)
  flip_eq := dart_flip data root cubic first second

omit cubic first second in
private theorem all_vertices_separated : ∀ u v : Vertex, u ≠ v → ∀ s : Fin 3,
    diagram.girthApart (u,0) (v,s) = true := by
  decide +kernel

/-- The entire eight-vertex reading is injective in every triangle- and
four-cycle-free graph. The face periods supply the reading itself. -/
theorem vertex_injective
    (triangles : Realization.TriangleFree (G := G))
    (squares : Realization.FourCycleFree (G := G)) :
    Function.Injective (vertex data root) := by
  let F := realization data root cubic first second
  intro u v same
  by_contra different
  obtain ⟨s,actual⟩ := F.slots_surjective v (F.dart (u,0)) ((F.fst _).trans same)
  exact F.girthApart_sound triangles squares (all_vertices_separated u v different s) actual.symm

/-- Original cyclic-five geometry supplies injectivity and all six exposed
ports of the face-derived core. No colouring or further face length occurs. -/
theorem geometry
    (regular : G.IsRegularOfDegree 3) (cyclic : CyclicallyFiveEdgeConnected G)
    (space : 11 ≤ Fintype.card V) :
    Function.Injective (vertex data root) ∧
      ∀ p : Realization.Unpaired (P := diagram),
        ¬ (realization data root cubic first second).imageSide
          ((realization data root cubic first second).dart p.val).snd := by
  obtain ⟨triangles,squares⟩ := Realization.girth_of_cyclicallyFive data regular cyclic (by omega)
  have injective := vertex_injective data root cubic first second triangles squares
  refine ⟨injective,?_⟩
  exact Realization.unpaired_leaves_of_cyclicallyFive (realization data root cubic first second)
    injective six_ports (by decide) (by decide) (by simpa using space) regular cyclic

def slotDarts (injective : Function.Injective (vertex data root)) :
    Slot ≃ RetainedDart data.toRotationSystem (keep data root) :=
  Equiv.ofBijective (fun d => ⟨dart data root d,⟨d.1,
    (L0WiredCapTrace.dart_fst data root (traceSlot d)).symm⟩⟩) ⟨by
      intro d e same
      exact (realization data root cubic first second).dart_injective injective
        (congrArg Subtype.val same),by
      rintro ⟨d,v,atVertex⟩
      obtain ⟨s,equal⟩ := (realization data root cubic first second).slots_surjective v d atVertex.symm
      exact ⟨(v,s),Subtype.ext equal⟩⟩

def coreDarts (injective : Function.Injective (vertex data root)) :
    NewD ≃ RetainedDart data.toRotationSystem (keep data root) :=
  coordinates.trans (slotDarts data root cubic first second injective)

def coreVertices (injective : Function.Injective (vertex data root)) :
    Fin 8 ≃ {v // keep data root v} :=
  modelVertex.trans ((realization data root cubic first second).vertexEquiv injective)

/-- An exact literal-core isomorphism, including every internal dart,
ordered port and cyclic vertex rotation. The geometric consumer below
derives its noncollision and exposure premises from the original source. -/
def occurrence (injective : Function.Injective (vertex data root))
    (exposed : ∀ p : Realization.Unpaired (P := diagram),
      ¬ (realization data root cubic first second).imageSide
        ((realization data root cubic first second).dart p.val).snd) :
    OpenTangleIsomorphism.Iso pentagons
      (ofVertexSide data.toRotationSystem (keep data root) (insideRoot data root)) := by
  let F := realization data root cubic first second
  let D := coreDarts data root cubic first second injective
  apply OpenTangleIsomorphism.ofRetainedDarts pentagons data.toRotationSystem
    (keep data root) (insideRoot data root)
    (coreVertices data root cubic first second injective) D
  · intro i
    change F.imageSide (F.dart (coordinates (.inl i))).snd
    rw [F.snd_of_flip (coordinates_internal i)]
    exact ⟨_,rfl⟩
  · intro p
    exact exposed ⟨coordinates (.inr p),coordinates_boundary p⟩
  · intro i
    exact (F.flip_eq _ _ (coordinates_internal i)).symm
  · intro d
    apply Subtype.ext
    change F.vertex (modelVertex (pentagons.vertOf d)) = (F.dart (coordinates d)).fst
    rw [F.fst,coordinates_vertex]
  · intro d
    apply Subtype.ext
    change F.dart (coordinates (pentagons.rho d)) = data.vertexRotation (F.dart (coordinates d))
    rw [coordinates_rotate]
    exact F.rotate_eq _

/-- Every admitted adjacent pentagonal reading supplies the entire literal
core occurrence. No favourable coordinates, colouring or native face bounds
are parameters. -/
def occurrence_of_cyclicallyFive
    (regular : G.IsRegularOfDegree 3) (cyclic : CyclicallyFiveEdgeConnected G)
    (space : 11 ≤ Fintype.card V) :
    OpenTangleIsomorphism.Iso pentagons
      (ofVertexSide data.toRotationSystem (keep data root) (insideRoot data root)) :=
  occurrence data root cubic first second
    (geometry data root cubic first second regular cyclic space).1
    (geometry data root cubic first second regular cyclic space).2

omit cubic first second in
/-- The source's two adjacent facial lengths supply the exact eight-vertex
core and every six-port observation. Other source face lengths are unrestricted. -/
def recognize
    (sphere : BridgelessSphericalCubicMapData data.toRotationSystem)
    (cyclic : CyclicallyFiveEdgeConnected G) (space : 11 ≤ Fintype.card V)
    (leftFive : (data.toRotationSystem.faceOrbit root).card = 5)
    (rightFive : (data.toRotationSystem.faceOrbit root.symm).card = 5) :
    OpenTangleIsomorphism.Iso pentagons
      (ofVertexSide data.toRotationSystem (keep data root) (insideRoot data root)) := by
  have period (d : G.Dart) (length : (data.toRotationSystem.faceOrbit d).card = 5) :
      (data.toRotationSystem.phi ^ 5) d = d := by
    simpa only [length] using
      (GoertzelV24OrbitFaceCyclicOrder.phi_isCycleOn_faceOrbit data.toRotationSystem d).pow_card_apply
        (data.toRotationSystem.mem_faceOrbit_self d)
  have next : data.toRotationSystem.phi root.symm = data.vertexRotation root := rfl
  have same : data.toRotationSystem.faceOrbit (data.vertexRotation root) =
      data.toRotationSystem.faceOrbit root.symm := by
    rw [← next]
    exact data.toRotationSystem.faceOrbit_of_mem
      (data.toRotationSystem.phi_mem_faceOrbit (data.toRotationSystem.mem_faceOrbit_self root.symm))
  have regular : G.IsRegularOfDegree 3 := by
    have backed := data.toRotationSystem_isCubic_iff.mp sphere.spherical.cubic
    intro v
    exact (GoertzelV24CubicSmallBoundaryCycle.degree_instance_independent v _ _).trans (backed v)
  exact occurrence_of_cyclicallyFive data root
    (cubic3_of data.toRotationSystem sphere.spherical.cubic sphere.vertexRotationCyclic)
    (period _ (same ▸ rightFive)) (period _ leftFive)
    regular cyclic space

omit cubic first second in
theorem recognized_port
    (sphere : BridgelessSphericalCubicMapData data.toRotationSystem)
    (cyclic : CyclicallyFiveEdgeConnected G) (space : 11 ≤ Fintype.card V)
    (leftFive : (data.toRotationSystem.faceOrbit root).card = 5)
    (rightFive : (data.toRotationSystem.faceOrbit root.symm).card = 5) (p : Fin 6) :
    ((recognize data root sphere cyclic space leftFive rightFive).boundary p).val.val =
      dart data root (coordinates (.inr p)) := rfl

omit cubic first second in
theorem recognized_return
    (sphere : BridgelessSphericalCubicMapData data.toRotationSystem)
    (cyclic : CyclicallyFiveEdgeConnected G) (space : 11 ≤ Fintype.card V)
    (leftFive : (data.toRotationSystem.faceOrbit root).card = 5)
    (rightFive : (data.toRotationSystem.faceOrbit root.symm).card = 5) (p : Fin 6) :
    OpenTanglePortReplacement.returnCode
      (ofVertexSide data.toRotationSystem (keep data root) (insideRoot data root))
      ((recognize data root sphere cyclic space leftFive rightFive).boundary p) =
      (recognize data root sphere cyclic space leftFive rightFive).boundary (p+1) := by
  let e := recognize data root sphere cyclic space leftFive rightFive
  have result := congrArg (fun f => f (e.boundary p)) e.returnCode
  simpa only [Equiv.permCongr_apply,Equiv.symm_apply_apply,pentagons_return] using result.symm

omit cubic first second

open GoertzelV24ComplementaryShoreBoundaryOrder GoertzelV24DeletedRegionRotationSplice
open GoertzelV24OpenTangleBoundaryReindexColor GoertzelV24VertexSideReassembly

def deleted : Finset V := Finset.univ.image (vertex data root)

omit [Fintype V] [DecidableRel G.Adj] in
theorem deletedSide_eq : deletedSideKeep (deleted data root) = keep data root := by
  funext v
  apply propext
  simp [deletedSideKeep,deletedRegionKeep,deleted,keep]

private def transportOccurrence {K L : V → Prop} (equal : K = L)
    (r : RetainedDart data.toRotationSystem K)
    (e : OpenTangleIsomorphism.Iso pentagons (ofVertexSide data.toRotationSystem K r)) :
    OpenTangleIsomorphism.Iso pentagons
      (ofVertexSide data.toRotationSystem L (equal ▸ r)) := by
  cases equal
  exact e

def inside : RetainedDart data.toRotationSystem (deletedSideKeep (deleted data root)) :=
  (deletedSide_eq data root).symm ▸ insideRoot data root

section Reassembly
variable (sphere : BridgelessSphericalCubicMapData data.toRotationSystem)
  (cyclic : CyclicallyFiveEdgeConnected G) (space : 11 ≤ Fintype.card V)
  (leftFive : (data.toRotationSystem.faceOrbit root).card = 5)
  (rightFive : (data.toRotationSystem.faceOrbit root.symm).card = 5)

def sourceOccurrence : OpenTangleIsomorphism.Iso pentagons
    (ofVertexSide data.toRotationSystem (deletedSideKeep (deleted data root)) (inside data root)) :=
  transportOccurrence data (deletedSide_eq data root).symm (insideRoot data root)
    (recognize data root sphere cyclic space leftFive rightFive)

abbrev order := OpenTangleVertexOccurrence.ports data.toRotationSystem
  (deleted data root) (inside data root) pentagons
  (sourceOccurrence data root sphere cyclic space leftFive rightFive)

abbrev rawOutside := OpenTangleVertexOccurrence.outside data.toRotationSystem
  (deleted data root) (inside data root) pentagons
  (sourceOccurrence data root sphere cyclic space leftFive rightFive) 0

abbrev OutsideVertex := {v : V // deletedRegionKeep (deleted data root) v}
abbrev OutsideInterior := InternalDart data.toRotationSystem (deletedRegionKeep (deleted data root))

/-- The actual complementary exterior, retaining its entire incidence data,
with the six ports in the recognized core's original cyclic coordinates. -/
def outside : OpenTangleData (OutsideVertex data root) (OutsideInterior data root) (Fin 6) :=
  (rawOutside data root sphere cyclic space leftFive rightFive).reindexBoundary
    (order data root sphere cyclic space leftFive rightFive)

abbrev expanded := (outside data root sphere cyclic space leftFive rightFive).composeRotationSystem
  pentagons (Equiv.refl (Fin 6))

abbrev rawAssembled := OpenTangleVertexOccurrence.assembled data.toRotationSystem
  (deleted data root) (inside data root) pentagons
  (sourceOccurrence data root sphere cyclic space leftFive rightFive) 0

def normalizeDarts : (expanded data root sphere cyclic space leftFive rightFive).D ≃
    (rawAssembled data root sphere cyclic space leftFive rightFive).D :=
  Equiv.sumCongr (Equiv.refl _)
    (Equiv.sumCongr (order data root sphere cyclic space leftFive rightFive) (Equiv.refl _))

theorem normalize_alpha (d : (expanded data root sphere cyclic space leftFive rightFive).D) :
    normalizeDarts data root sphere cyclic space leftFive rightFive
      ((expanded data root sphere cyclic space leftFive rightFive).alpha d) =
      (rawAssembled data root sphere cyclic space leftFive rightFive).alpha
        (normalizeDarts data root sphere cyclic space leftFive rightFive d) := by
  rcases d with (i | j) | (p | q)
  · rfl
  · rfl
  · change Sum.inr (Sum.inr p) = Sum.inr (Sum.inr
      ((order data root sphere cyclic space leftFive rightFive).symm
        (order data root sphere cyclic space leftFive rightFive p)))
    rw [Equiv.symm_apply_apply]
  · rfl

theorem normalize_vertex (d : (expanded data root sphere cyclic space leftFive rightFive).D) :
    (expanded data root sphere cyclic space leftFive rightFive).vertOf d =
      (rawAssembled data root sphere cyclic space leftFive rightFive).vertOf
        (normalizeDarts data root sphere cyclic space leftFive rightFive d) := by
  rcases d with (i | j) | (p | q) <;> rfl

theorem normalize_rotation (d : (expanded data root sphere cyclic space leftFive rightFive).D) :
    normalizeDarts data root sphere cyclic space leftFive rightFive
      ((expanded data root sphere cyclic space leftFive rightFive).rho d) =
      (rawAssembled data root sphere cyclic space leftFive rightFive).rho
        (normalizeDarts data root sphere cyclic space leftFive rightFive d) :=
  reindexedLeftCompositeDartEquiv_rotation
    (rawOutside data root sphere cyclic space leftFive rightFive) pentagons
    (order data root sphere cyclic space leftFive rightFive).symm
    (order data root sphere cyclic space leftFive rightFive).symm d

def sourceDarts : (expanded data root sphere cyclic space leftFive rightFive).D ≃ data.toRotationSystem.D :=
  (normalizeDarts data root sphere cyclic space leftFive rightFive).trans
    (OpenTangleVertexOccurrence.darts data.toRotationSystem (deleted data root) (inside data root)
      pentagons (sourceOccurrence data root sphere cyclic space leftFive rightFive) 0)

def sourceVertices : (OutsideVertex data root ⊕ Fin 8) ≃ V :=
  OpenTangleVertexOccurrence.vertices data.toRotationSystem (deleted data root) (inside data root)
    pentagons (sourceOccurrence data root sphere cyclic space leftFive rightFive)

theorem source_alpha (d : (expanded data root sphere cyclic space leftFive rightFive).D) :
    sourceDarts data root sphere cyclic space leftFive rightFive
      ((expanded data root sphere cyclic space leftFive rightFive).alpha d) =
      data.toRotationSystem.alpha (sourceDarts data root sphere cyclic space leftFive rightFive d) := by
  unfold sourceDarts
  simp only [Equiv.trans_apply,normalize_alpha]
  exact OpenTangleVertexOccurrence.darts_alpha data.toRotationSystem (deleted data root) (inside data root)
    pentagons (sourceOccurrence data root sphere cyclic space leftFive rightFive) 0 _

theorem source_vertex (d : (expanded data root sphere cyclic space leftFive rightFive).D) :
    sourceVertices data root sphere cyclic space leftFive rightFive
      ((expanded data root sphere cyclic space leftFive rightFive).vertOf d) =
      data.toRotationSystem.vertOf (sourceDarts data root sphere cyclic space leftFive rightFive d) := by
  rw [normalize_vertex]
  exact OpenTangleVertexOccurrence.darts_vertex data.toRotationSystem (deleted data root) (inside data root)
    pentagons (sourceOccurrence data root sphere cyclic space leftFive rightFive) 0 _

theorem source_rotation (d : (expanded data root sphere cyclic space leftFive rightFive).D) :
    sourceDarts data root sphere cyclic space leftFive rightFive
      ((expanded data root sphere cyclic space leftFive rightFive).rho d) =
      data.toRotationSystem.rho (sourceDarts data root sphere cyclic space leftFive rightFive d) := by
  unfold sourceDarts
  simp only [Equiv.trans_apply,normalize_rotation]
  exact OpenTangleVertexOccurrence.darts_rotation data.toRotationSystem (deleted data root) (inside data root)
    pentagons (sourceOccurrence data root sphere cyclic space leftFive rightFive) 0 _

/-- The normalized exterior and literal pentagon pair reassemble the
original spherical cubic map with its original rotations. -/
theorem expanded_class : BridgelessSphericalCubicMapData
    (expanded data root sphere cyclic space leftFive rightFive) := by
  let d := sourceDarts data root sphere cyclic space leftFive rightFive
  let v := sourceVertices data root sphere cyclic space leftFive rightFive
  apply RotationSystemExactTransport.mapClass data.toRotationSystem _ d.symm v.symm _ _ _ sphere
  · intro x
    apply d.injective
    rw [Equiv.apply_symm_apply,source_alpha,Equiv.apply_symm_apply]
  · intro x
    apply v.injective
    rw [Equiv.apply_symm_apply,source_vertex,Equiv.apply_symm_apply]
  · intro x
    apply d.injective
    rw [Equiv.apply_symm_apply,source_rotation,Equiv.apply_symm_apply]

include sphere cyclic space leftFive rightFive in
theorem source_vertex_count : Fintype.card (OutsideVertex data root) + 8 = Fintype.card V :=
  OpenTangleVertexOccurrence.vertex_count data.toRotationSystem (deleted data root) (inside data root)
    pentagons (sourceOccurrence data root sphere cyclic space leftFive rightFive)

/-- Every sewn colouring reconstructs an actual original colouring,
retaining all edge readings through the same source dart equivalence. -/
theorem reassemble_colouring
    (c : (expanded data root sphere cyclic space leftFive rightFive).EdgeColoring Color)
    (proper : (expanded data root sphere cyclic space leftFive rightFive).IsTaitEdgeColoring c) :
    ∃ result : data.toRotationSystem.EdgeColoring Color, data.toRotationSystem.IsTaitEdgeColoring result ∧
      ∀ d, result (data.toRotationSystem.edgeOf (sourceDarts data root sphere cyclic space leftFive rightFive d)) =
        c ((expanded data root sphere cyclic space leftFive rightFive).edgeOf d) :=
  exists_taitColoring_of_dartEquiv _ _ (sourceDarts data root sphere cyclic space leftFive rightFive)
    (sourceVertices data root sphere cyclic space leftFive rightFive)
    (source_alpha data root sphere cyclic space leftFive rightFive)
    (source_vertex data root sphere cyclic space leftFive rightFive) c proper

end Reassembly

end
end Mettapedia.GraphTheory.FourColor.L0PentagonPairRecognition
