import Mettapedia.GraphTheory.FourColor.L0WiredCapDecomposition
import Mettapedia.GraphTheory.FourColor.FullereneL0Geometry

/-! # The original four-vertex path in the same source trace

The path occurrence, its rotations and the six boundary ports are derived
from the eleven-vertex trace. Its original exterior ports coincide with
the cap decomposition's ports; no boundary relabelling is assumed.
-/
namespace Mettapedia.GraphTheory.FourColor.L0WiredCapPath

open _root_.SimpleGraph SimpleGraphDartRotation
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24RotationCutDartDecomposition GoertzelV24DeletedRegionRotationSplice
open GoertzelV24ComplementaryShoreBoundaryOrder GoertzelV24VertexSideReassembly
open L0WiredCapTrace L0WiredCapDecomposition FullereneL0ColourContract
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def pathSlot : OldD → Slot
  | .inl (e,false) => ![(3,2),(8,2),(9,2)] e
  | .inl (e,true) => ![(8,1),(9,0),(10,0)] e
  | .inr p => ![(3,1),(9,1),(10,1),(10,2),(8,0),(3,0)] p

theorem pathSlot_vertex : ∀ d, (pathSlot d).1 = pathVertex (oldVert d) := by decide +kernel
theorem pathSlot_injective : Function.Injective pathSlot := by decide +kernel
theorem pathVertex_injective : Function.Injective pathVertex := by decide +kernel
theorem pathSlot_surjective : ∀ (v : Fin 4) (s : Fin 3), ∃ d, pathSlot d = (pathVertex v,s) := by
  decide +kernel
theorem pathSlot_flip : ∀ i : OldI,
    diagram.flip (pathSlot (.inl i)) = some (pathSlot (.inl (old.alpha i))) := by decide +kernel
theorem pathSlot_rotation : ∀ d,
    pathSlot (FullereneL0Geometry.tree.rho d) = rotate (pathSlot d) := by decide +kernel

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (root : G.Dart)
  (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
  (closing : Closings data root)
  (injective : Function.Injective (vertex data root))
  (exposed : ∀ p : PartialCubicDartSeparation.Realization.Unpaired (P := diagram),
    ¬ (realization data root cubic closing).imageSide
      ((realization data root cubic closing).dart p.val).snd)
local instance pathEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

abbrev keep := deletedSideKeep (pathDeleted data root)

omit [Fintype V] [DecidableRel G.Adj] in
theorem path_kept (v : Fin 4) : keep data root (vertex data root (pathVertex v)) := by
  exact not_not_intro (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩)

def vertices : Fin 4 ≃ {v // keep data root v} :=
  Equiv.ofBijective (fun v => ⟨vertex data root (pathVertex v),path_kept data root v⟩) ⟨by
    intro v w same
    exact pathVertex_injective (injective (congrArg Subtype.val same)),by
    intro v
    have mem : v.val ∈ pathDeleted data root := by
      simpa only [keep,deletedSideKeep,deletedRegionKeep,not_not] using v.property
    obtain ⟨w,_,hw⟩ := Finset.mem_image.mp mem
    exact ⟨w,Subtype.ext hw⟩⟩

theorem dart_kept (d : OldD) : keep data root (dart data root (pathSlot d)).fst := by
  rw [dart_fst,pathSlot_vertex]
  exact path_kept data root _

def darts : OldD ≃ RetainedDart data.toRotationSystem (keep data root) :=
  Equiv.ofBijective (fun d => ⟨dart data root (pathSlot d),dart_kept data root d⟩) ⟨by
    intro d e same
    apply pathSlot_injective
    exact (realization data root cubic closing).dart_injective injective (congrArg Subtype.val same),by
    intro d
    have mem : d.val.fst ∈ pathDeleted data root := by
      have retained := d.property
      change ¬¬(d.val.fst ∈ pathDeleted data root) at retained
      exact not_not.mp retained
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp mem
    obtain ⟨s,hs⟩ := dart_surjective_at data root cubic (pathVertex v) d.val hv.symm
    obtain ⟨p,hp⟩ := pathSlot_surjective v s
    refine ⟨p,Subtype.ext ?_⟩
    simpa only [hp] using hs⟩

def inside : RetainedDart data.toRotationSystem (keep data root) :=
  darts data root cubic closing injective (.inr 0)

theorem native_port_opposite (p : Fin 6) :
    ambient data root cubic closing injective exposed (.inr (L0WiredCapPhysical.nativeOrder p)) =
      (dart data root (pathSlot (.inr p))).symm := by
  fin_cases p
  · exact (dart_flip data root cubic closing (3,1) (4,0) (by decide +kernel)).symm
  · exact (dart_flip data root cubic closing (9,1) (5,2) (by decide +kernel)).symm
  · exact q_port data root cubic closing injective exposed (.inr 0)
  · exact q_port data root cubic closing injective exposed (.inr 1)
  · exact q_port data root cubic closing injective exposed (.inr 2)
  · exact (dart_flip data root cubic closing (3,0) (2,1) (by decide +kernel)).symm

def occurrence : OpenTangleIsomorphism.Iso FullereneL0Geometry.tree
    (ofVertexSide data.toRotationSystem (keep data root) (inside data root cubic closing injective)) := by
  apply OpenTangleIsomorphism.ofRetainedDarts FullereneL0Geometry.tree data.toRotationSystem
    (keep data root) (inside data root cubic closing injective) (vertices data root injective)
    (darts data root cubic closing injective)
  · intro i
    have reversed := dart_flip data root cubic closing _ _ (pathSlot_flip i)
    have h := dart_kept data root (.inl (old.alpha i))
    change keep data root (dart data root (pathSlot (.inl i))).symm.fst
    rw [reversed]
    exact h
  · intro p h
    have retained := ambient_native data root cubic closing injective exposed
      (.inr (L0WiredCapPhysical.nativeOrder p))
    rw [native_port_opposite] at retained
    exact h retained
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

abbrev ports := OpenTangleVertexOccurrence.ports data.toRotationSystem (pathDeleted data root)
  (inside data root cubic closing injective) FullereneL0Geometry.tree
  (occurrence data root cubic closing injective exposed)

theorem ports_val (p : Fin 6) : (ports data root cubic closing injective exposed p).val.val =
    (dart data root (pathSlot (.inr p))).symm :=
  complementBoundaryAlphaEquiv_symm_val data.toRotationSystem (pathDeleted data root)
    ((occurrence data root cubic closing injective exposed).boundary p)

/-- The decomposition's ordered ports are precisely the six original
path exterior darts, in the literal path's cyclic order. -/
theorem ordered_ports :
    L0WiredCapPhysical.nativeOrder.trans
      (isomorphism data root cubic closing injective exposed).boundary =
        ports data root cubic closing injective exposed := by
  apply Equiv.ext
  intro p
  apply Subtype.ext
  apply Subtype.ext
  change ambient data root cubic closing injective exposed (.inr (L0WiredCapPhysical.nativeOrder p)) =
    (ports data root cubic closing injective exposed p).val.val
  rw [ports_val,native_port_opposite]

end
end Mettapedia.GraphTheory.FourColor.L0WiredCapPath
