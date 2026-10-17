import Mettapedia.GraphTheory.FourColor.L0BlueClosingCore
import Mettapedia.GraphTheory.FourColor.OpenTangleDartRecognition
import Mettapedia.GraphTheory.FourColor.OpenTangleVertexSideReturn

/-! # The literal twelve-vertex core and its boundary return

Every dart is retained. The actual source geometry supplies the exposed
ports; the complete dart isomorphism transports the local eight-port
boundary cycle to the original map.
-/
namespace Mettapedia.GraphTheory.FourColor.L0BlueClosingPatch

open _root_.SimpleGraph SimpleGraphDartRotation PartialCubicDartSeparation
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24RotationCutDartDecomposition GoertzelV24ComplementaryShoreBoundaryOrder
open GoertzelV24DeletedRegionRotationSplice
open OpenTanglePortReplacement PermutationFirstReturnRestriction
open SerialTangleFaceTransfer OpenTangleMarkedFace SerialTangleFaceCode
open GoertzelV24OrderedCutFaceReturnProfile GoertzelV24CompositeSeamMultigraph
open GoertzelV24BoundaryEssentialGluing
open L0RedClosingTrace L0BlueClosingCore
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

abbrev Interior := Fin 14 × Bool
abbrev D := Interior ⊕ Fin 8

def toSlot : D → CoreSlot
  | .inl (e,false) => ![(0,2),(0,1),(0,0),(1,1),(2,1),(3,1),(4,2),(5,1),(6,1),(1,2),(8,2),(9,1),(2,2),(10,2)] e
  | .inl (e,true) => ![(1,0),(4,1),(7,1),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,1),(9,0),(11,0),(10,0),(11,1)] e
  | .inr p => port p

def ofSlot (d : CoreSlot) : D := ![![.inl (2,false),.inl (1,false),.inl (0,false)],![.inl (0,true),.inl (3,false),.inl (9,false)],![.inl (3,true),.inl (4,false),.inl (12,false)],![.inl (4,true),.inl (5,false),.inr 3],![.inl (5,true),.inl (1,true),.inl (6,false)],![.inl (6,true),.inl (7,false),.inr 2],![.inl (7,true),.inl (8,false),.inr 1],![.inl (8,true),.inl (2,true),.inr 0],![.inr 7,.inl (9,true),.inl (10,false)],![.inl (10,true),.inl (11,false),.inr 6],![.inl (12,true),.inr 4,.inl (13,false)],![.inl (11,true),.inl (13,true),.inr 5]] d.1 d.2

def coordinates : D ≃ CoreSlot where
  toFun := toSlot
  invFun := ofSlot
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def slotRotation : Equiv.Perm CoreSlot where
  toFun d := (d.1,d.2+1)
  invFun d := (d.1,d.2-1)
  left_inv := by intro d; simp
  right_inv := by intro d; simp

def edgeFlip : Equiv.Perm Interior where
  toFun d := (d.1,!d.2)
  invFun d := (d.1,!d.2)
  left_inv := by rintro ⟨e,b⟩;cases b <;> rfl
  right_inv := by rintro ⟨e,b⟩;cases b <;> rfl

def piece : OpenTangleData CoreVertex Interior (Fin 8) where
  interiorVert i := (coordinates (.inl i)).1
  boundaryVert p := (coordinates (.inr p)).1
  interiorAlpha := edgeFlip
  interiorAlpha_involutive := by rintro ⟨e,b⟩;cases b <;> rfl
  interiorAlpha_fixfree := by rintro ⟨e,b⟩;cases b <;> simp [edgeFlip]
  rho := (coordinates.trans slotRotation).trans coordinates.symm
  vert_rho := by decide +kernel
  interior_no_self_loops := by decide +kernel
  outer := .inr 0

theorem piece_vert (d : D) : piece.vertOf d = (coordinates d).1 := by cases d <;> rfl
theorem piece_rotate (d : D) : coordinates (piece.rho d) = core.rotate (coordinates d) := by
  simp [piece,Equiv.trans_apply,slotRotation,core]
theorem internal_flip : ∀ i : Interior,
    core.flip (coordinates (.inl i)) = some (coordinates (.inl (edgeFlip i))) := by decide +kernel
theorem boundary_flip : ∀ p : Fin 8, core.flip (coordinates (.inr p)) = none := by decide +kernel

local instance boundaryDecidable (d : D) : Decidable (Boundary d) := by
  cases d with
  | inl _ => exact isFalse id
  | inr _ => exact isTrue trivial

theorem boundary_return (p : Fin 8) : returnCode piece p = p+1 := by
  have finite : ∀ p : Fin 8, ∃ n : Fin 5, 0 < n.val ∧
      ((openPhi piece)^n.val) (.inr p) = .inr (p+1) ∧
      ∀ i : Fin 5, 0 < i.val → i.val < n.val →
        ¬ Boundary (((openPhi piece)^i.val) (.inr p)) := by decide +kernel
  obtain ⟨n,hpos,hend,hbefore⟩ := finite p
  have arc : ReturnArc (openPhi piece) Boundary (.inr p) (.inr (p+1)) n.val := by
    refine ⟨hpos,hend,?_⟩
    intro i hi hin
    exact hbefore ⟨i,by omega⟩ hi hin
  have hr := nextHit_eq_of_returnArc (openPhi piece) Boundary
    ⟨.inr p,trivial⟩ ⟨.inr (p+1),trivial⟩ arc
  change boundaryCoordinate Interior (Fin 8)
    (nextHitPerm (openPhi piece) Boundary ⟨.inr p,trivial⟩) = p+1
  rw [hr]
  rfl

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (root : G.Dart)
  (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
  (closing : Closings data root)
local instance bluePatchEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

abbrev F := coreRealization (realization data root cubic closing)
def deleted : Finset V := Finset.univ.image (fun v => vertex data root (coreVertex v))
abbrev keep := deletedSideKeep (deleted data root)

theorem keep_iff (v : V) : keep data root v ↔ (F data root cubic closing).imageSide v := by
  simp [keep,deletedSideKeep,deletedRegionKeep,deleted,Realization.imageSide,
    F,coreRealization,realization]

omit [Fintype V] [DecidableRel G.Adj] in
theorem vertex_kept (v : CoreVertex) : keep data root (vertex data root (coreVertex v)) := by
  simp [keep,deletedSideKeep,deletedRegionKeep,deleted]

def rawDart (d : D) : G.Dart := (F data root cubic closing).dart (coordinates d)

theorem dart_kept (d : D) : keep data root (rawDart data root cubic closing d).fst := by
  rw [rawDart,(F data root cubic closing).fst]
  exact vertex_kept data root _

def insideRoot : RetainedDart data.toRotationSystem (keep data root) :=
  ⟨rawDart data root cubic closing (.inr 0),dart_kept data root cubic closing _⟩

def vertices (injective : Function.Injective (vertex data root)) :
    CoreVertex ≃ {v // keep data root v} :=
  Equiv.ofBijective (fun v => ⟨vertex data root (coreVertex v),vertex_kept data root v⟩) ⟨by
    intro a b same
    exact core_injective (realization data root cubic closing) injective
      (congrArg Subtype.val same),by
    intro v
    obtain ⟨w,hw⟩ := (keep_iff data root cubic closing v.val).mp v.property
    exact ⟨w,Subtype.ext hw⟩⟩

def darts (injective : Function.Injective (vertex data root)) :
    D ≃ RetainedDart data.toRotationSystem (keep data root) :=
  Equiv.ofBijective (fun d => ⟨rawDart data root cubic closing d,dart_kept data root cubic closing d⟩) ⟨by
    intro a b same
    apply coordinates.injective
    exact (F data root cubic closing).dart_injective
      (core_injective (realization data root cubic closing) injective) (congrArg Subtype.val same),by
    intro d
    obtain ⟨v,hv⟩ := (keep_iff data root cubic closing d.val.fst).mp d.property
    obtain ⟨s,hs⟩ := (F data root cubic closing).slots_surjective v d.val hv.symm
    refine ⟨coordinates.symm (v,s),Subtype.ext ?_⟩
    simpa only [rawDart,Equiv.apply_symm_apply] using hs⟩

def occurrence (injective : Function.Injective (vertex data root))
    (exposed : ∀ p : Realization.Unpaired (P := core),
      ¬ (F data root cubic closing).imageSide ((F data root cubic closing).dart p.val).snd) :
    OpenTangleIsomorphism.Iso piece
      (ofVertexSide data.toRotationSystem (keep data root) (insideRoot data root cubic closing)) := by
  apply OpenTangleIsomorphism.ofRetainedDarts piece data.toRotationSystem (keep data root)
    (insideRoot data root cubic closing) (vertices data root cubic closing injective)
    (darts data root cubic closing injective)
  · intro i
    have reversed := (F data root cubic closing).flip_eq _ _ (internal_flip i)
    apply (keep_iff data root cubic closing _).mpr
    refine ⟨(coordinates (.inl (edgeFlip i))).1,?_⟩
    exact ((F data root cubic closing).fst _).symm.trans
      (congrArg (fun d : G.Dart => d.fst) reversed).symm
  · intro p kept
    exact exposed ⟨coordinates (.inr p),boundary_flip p⟩
      ((keep_iff data root cubic closing _).mp kept)
  · intro i
    exact ((F data root cubic closing).flip_eq _ _ (internal_flip i)).symm
  · intro d
    apply Subtype.ext
    exact (piece_vert d) ▸ ((F data root cubic closing).fst (coordinates d)).symm
  · intro d
    apply Subtype.ext
    change (F data root cubic closing).dart (coordinates (piece.rho d)) =
      data.vertexRotation ((F data root cubic closing).dart (coordinates d))
    rw [piece_rotate]
    exact (F data root cubic closing).rotate_eq _

include cubic closing in
theorem actual_connected : (G.induce {v | keep data root v}).Connected := by
  have same : {v | keep data root v} = {v | (F data root cubic closing).imageSide v} := by
    ext v;exact keep_iff data root cubic closing v
  rw [same]
  exact core_connected (realization data root cubic closing)

end
end Mettapedia.GraphTheory.FourColor.L0BlueClosingPatch
