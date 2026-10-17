import Mettapedia.GraphTheory.FourColor.L0RedClosingSeparation
import Mettapedia.GraphTheory.FourColor.L0ShoreCompletion
import Mettapedia.GraphTheory.FourColor.OpenTangleDartRecognition

/-! # The original path and its exact exterior in the red trace

Girth excludes extra edges inside the four-vertex path. Its exact
occurrence supplies the complementary shore and all six ordered original
ports, with their actual ambient dart readings.
-/
namespace Mettapedia.GraphTheory.FourColor.L0RedClosingPath

open _root_.SimpleGraph SimpleGraphDartRotation PartialCubicDartSeparation
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24RotationCutDartDecomposition GoertzelV24DeletedRegionRotationSplice
open GoertzelV24ComplementaryShoreBoundaryOrder
open GoertzelV24VertexSideReassembly
open L0RedClosingTrace FullereneL0ColourContract
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

def pathVertex : Fin 4 → Vertex := ![1,8,9,10]
def pathSlot : OldD → Slot
  | .inl (e,false) => ![(1,2),(8,2),(9,2)] e
  | .inl (e,true) => ![(8,1),(9,0),(10,0)] e
  | .inr p => ![(1,1),(9,1),(10,1),(10,2),(8,0),(1,0)] p
def pathFlip (d : Fin 4 × Fin 3) : Option (Fin 4 × Fin 3) :=
  ![![none,none,some (1,1)],![none,some (0,2),some (2,0)],
    ![some (1,2),none,some (3,0)],![some (2,2),none,none]] d.1 d.2
def pathDiagram : Diagram (Fin 4) where
  rotate d := (d.1,d.2+1)
  flip := pathFlip
  flip_reverse := by decide +kernel

theorem pathVertex_injective : Function.Injective pathVertex := by decide +kernel
theorem pathSlot_vertex : ∀ d, (pathSlot d).1 = pathVertex (oldVert d) := by decide +kernel
theorem pathSlot_injective : Function.Injective pathSlot := by decide +kernel
theorem pathSlot_surjective : ∀ v s, ∃ d, pathSlot d = (pathVertex v,s) := by decide +kernel
theorem pathSlot_flip : ∀ i : OldI,
    flip (pathSlot (.inl i)) = some (pathSlot (.inl (old.alpha i))) := by decide +kernel
theorem pathSlot_rotation : ∀ d,
    pathSlot (FullereneL0Geometry.tree.rho d) = rotate (pathSlot d) := by decide +kernel

private theorem path_flip : ∀ d e, pathDiagram.flip d = some e →
    diagram.flip (pathVertex d.1,d.2) = some (pathVertex e.1,e.2) := by decide +kernel
private theorem path_boundary : ∀ d : OldD,
    pathDiagram.flip (oldVert d,(pathSlot d).2) = none ↔ ∃ p, d = .inr p := by decide +kernel
private theorem short_or_equal : ∀ u v : Fin 4, u = v ∨
    pathDiagram.pathCheck 1 u v = true ∨ pathDiagram.pathCheck 2 u v = true ∨
      pathDiagram.pathCheck 3 u v = true := by decide +kernel

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (F : Realization diagram G)
local instance redPathEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

def pathRealization : Realization pathDiagram G where
  vertex v := F.vertex (pathVertex v)
  dart d := F.dart (pathVertex d.1,d.2)
  fst d := F.fst _
  slots_injective v := F.slots_injective _
  slots_surjective v d same := F.slots_surjective _ d same
  rotation := F.rotation
  rotate_eq d := by
    simpa only [pathDiagram,diagram,rotate] using F.rotate_eq (pathVertex d.1,d.2)
  flip_eq d e known := F.flip_eq _ _ (path_flip d e known)

theorem path_exposed (injective : Function.Injective F.vertex)
    (triangles : Realization.TriangleFree (G := G))
    (squares : Realization.FourCycleFree (G := G))
    (p : Realization.Unpaired (P := pathDiagram)) :
    ¬ (pathRealization F).imageSide ((pathRealization F).dart p.val).snd := by
  intro internal
  have inj : Function.Injective (pathRealization F).vertex := injective.comp pathVertex_injective
  obtain ⟨q,_,same⟩ := (pathRealization F).unpaired_mate inj p internal
  have excluded := (pathRealization F).unpaired_no_short_path inj triangles squares p q same
  rcases short_or_equal p.val.1 q.val.1 with equal | one | two | three
  · have endpoint := (congrArg (fun d : G.Dart => d.fst) same).trans ((pathRealization F).fst _)
    have loop := ((pathRealization F).fst p.val).trans (congrArg (pathRealization F).vertex equal)
    exact ((pathRealization F).dart p.val).adj.ne (loop.trans endpoint.symm)
  · exact Bool.noConfusion (excluded.1.symm.trans one)
  · exact Bool.noConfusion (excluded.2.1.symm.trans two)
  · exact Bool.noConfusion (excluded.2.2.symm.trans three)

variable (data : Data G) (root : G.Dart)
  (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
  (closing : Closings data root)
  (injective : Function.Injective (vertex data root))
  (triangles : Realization.TriangleFree (G := G))
  (squares : Realization.FourCycleFree (G := G))

def deleted : Finset V := Finset.univ.image (fun v => vertex data root (pathVertex v))
abbrev insideKeep := deletedSideKeep (deleted data root)
abbrev keep := deletedRegionKeep (deleted data root)

theorem path_kept (v : Fin 4) : insideKeep data root (vertex data root (pathVertex v)) := by
  exact not_not_intro (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩)

include injective in
theorem keep_iff (v : Vertex) : keep data root (vertex data root v) ↔ v ∉ Set.range pathVertex := by
  simp only [keep,deletedRegionKeep,deleted,Finset.mem_image,Finset.mem_univ,true_and]
  exact not_congr (by
    constructor
    · rintro ⟨w,same⟩; exact ⟨w,injective same⟩
    · rintro ⟨w,rfl⟩; exact ⟨w,rfl⟩)

def vertices : Fin 4 ≃ {v // insideKeep data root v} :=
  Equiv.ofBijective (fun v => ⟨vertex data root (pathVertex v),path_kept data root v⟩) ⟨by
    intro v w same
    exact pathVertex_injective (injective (congrArg Subtype.val same)),by
    intro v
    have mem : v.val ∈ deleted data root := by
      simpa only [insideKeep,deletedSideKeep,deletedRegionKeep,not_not] using v.property
    obtain ⟨w,_,hw⟩ := Finset.mem_image.mp mem
    exact ⟨w,Subtype.ext hw⟩⟩

theorem dart_kept (d : OldD) : insideKeep data root (dart data root (pathSlot d)).fst := by
  rw [dart_fst,pathSlot_vertex]
  exact path_kept data root _

def darts : OldD ≃ RetainedDart data.toRotationSystem (insideKeep data root) :=
  Equiv.ofBijective (fun d => ⟨dart data root (pathSlot d),dart_kept data root d⟩) ⟨by
    intro d e same
    apply pathSlot_injective
    exact (realization data root cubic closing).dart_injective injective (congrArg Subtype.val same),by
    intro d
    have mem : d.val.fst ∈ deleted data root := by
      have retained := d.property
      change ¬¬(d.val.fst ∈ deleted data root) at retained
      exact not_not.mp retained
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp mem
    obtain ⟨s,hs⟩ := dart_surjective_at data root cubic (pathVertex v) d.val hv.symm
    obtain ⟨p,hp⟩ := pathSlot_surjective v s
    refine ⟨p,Subtype.ext ?_⟩
    simpa only [hp] using hs⟩

def inside : RetainedDart data.toRotationSystem (insideKeep data root) :=
  darts data root cubic closing injective (.inr 0)

include cubic closing injective triangles squares in
theorem port_leaves (p : Fin 6) : keep data root (dart data root (pathSlot (.inr p))).snd := by
  have unpaired : pathDiagram.flip (oldVert (.inr p),(pathSlot (.inr p)).2) = none :=
    (path_boundary (.inr p)).mpr ⟨p,rfl⟩
  have out := path_exposed (realization data root cubic closing) injective triangles squares
    ⟨(oldVert (.inr p),(pathSlot (.inr p)).2),unpaired⟩
  have actual : (pathRealization (realization data root cubic closing)).dart
      (oldVert (.inr p),(pathSlot (.inr p)).2) = dart data root (pathSlot (.inr p)) := by
    change dart data root (pathVertex (oldVert (.inr p)),(pathSlot (.inr p)).2) = _
    rw [← pathSlot_vertex]
  intro member
  apply out
  rw [actual]
  obtain ⟨w,_,same⟩ := Finset.mem_image.mp member
  exact ⟨w,same⟩

def occurrence : OpenTangleIsomorphism.Iso FullereneL0Geometry.tree
    (ofVertexSide data.toRotationSystem (insideKeep data root) (inside data root cubic closing injective)) := by
  apply OpenTangleIsomorphism.ofRetainedDarts FullereneL0Geometry.tree data.toRotationSystem
    (insideKeep data root) (inside data root cubic closing injective) (vertices data root injective)
    (darts data root cubic closing injective)
  · intro i
    have reversed := dart_flip data root cubic closing _ _ (pathSlot_flip i)
    have h := dart_kept data root (.inl (old.alpha i))
    change insideKeep data root (dart data root (pathSlot (.inl i))).symm.fst
    rw [reversed]
    exact h
  · intro p h
    apply port_leaves data root cubic closing injective triangles squares p
    change ¬¬((dart data root (pathSlot (.inr p))).snd ∈ deleted data root) at h
    exact not_not.mp h
  · intro i
    exact (dart_flip data root cubic closing _ _ (pathSlot_flip i)).symm
  · intro d
    apply Subtype.ext
    change vertex data root (pathVertex (FullereneL0Geometry.tree.vertOf d)) =
      (dart data root (pathSlot d)).fst
    have hv : FullereneL0Geometry.tree.vertOf d = oldVert d := by cases d <;> rfl
    rw [hv,dart_fst,pathSlot_vertex]
  · intro d
    apply Subtype.ext
    change dart data root (pathSlot (FullereneL0Geometry.tree.rho d)) =
      data.vertexRotation (dart data root (pathSlot d))
    rw [pathSlot_rotation]
    exact dart_rotate data root cubic _

abbrev ports := L0ShoreCompletion.order data (deleted data root)
  (inside data root cubic closing injective)
  (occurrence data root cubic closing injective triangles squares)
abbrev outer := (ports data root cubic closing injective triangles squares 0).val
abbrev native := L0ShoreCompletion.shore data (deleted data root)
  (inside data root cubic closing injective)
  (occurrence data root cubic closing injective triangles squares)

theorem ports_val (p : Fin 6) : (ports data root cubic closing injective triangles squares p).val.val =
    (dart data root (pathSlot (.inr p))).symm :=
  complementBoundaryAlphaEquiv_symm_val data.toRotationSystem (deleted data root)
    ((occurrence data root cubic closing injective triangles squares).boundary p)

end
end Mettapedia.GraphTheory.FourColor.L0RedClosingPath
