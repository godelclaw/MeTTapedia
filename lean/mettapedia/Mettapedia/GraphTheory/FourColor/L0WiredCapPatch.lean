import Mettapedia.GraphTheory.FourColor.L0WiredCapSeparation
import Mettapedia.GraphTheory.FourColor.OpenTangleDartRecognition
import Mettapedia.GraphTheory.FourColor.OpenTangleVertexSideReturn

/-! # The literal eleven-vertex open patch and its actual occurrence

The complete dart bijection retains the three path edges, seven cap edges
and three joins. Injective face-derived vertices and exposed candidate ports
supply an exact open-tangle occurrence; no occurrence is an input.
-/
namespace Mettapedia.GraphTheory.FourColor.L0WiredCapPatch

open _root_.SimpleGraph SimpleGraphDartRotation
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24RotationCutDartDecomposition GoertzelV24ComplementaryShoreBoundaryOrder
open GoertzelV24DeletedRegionRotationSplice PartialCubicDartSeparation
open L0WiredCapTrace
open OpenTanglePortReplacement PermutationFirstReturnRestriction
open SerialTangleFaceTransfer OpenTangleMarkedFace
open SerialTangleFaceCode
open GoertzelV24OrderedCutFaceReturnProfile GoertzelV24CompositeSeamMultigraph
open GoertzelV24BoundaryEssentialGluing
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

abbrev Interior := Fin 13 × Bool
abbrev D := Interior ⊕ Fin 7

def toSlot : D → Slot
  | .inl (e,false) => ![(0,2),(0,1),(0,0),(1,1),(2,1),(3,1),(3,2),
      (4,2),(5,1),(5,2),(6,1),(8,2),(9,2)] e
  | .inl (e,true) => ![(1,0),(4,1),(7,1),(2,0),(3,0),(4,0),(8,1),
      (5,0),(6,0),(9,1),(7,0),(9,0),(10,0)] e
  | .inr p => ![(7,2),(6,2),(10,1),(10,2),(8,0),(2,2),(1,2)] p

def ofSlot (d : Slot) : D :=
  ![![.inl (2,false),.inl (1,false),.inl (0,false)],
    ![.inl (0,true),.inl (3,false),.inr 6],
    ![.inl (3,true),.inl (4,false),.inr 5],
    ![.inl (4,true),.inl (5,false),.inl (6,false)],
    ![.inl (5,true),.inl (1,true),.inl (7,false)],
    ![.inl (7,true),.inl (8,false),.inl (9,false)],
    ![.inl (8,true),.inl (10,false),.inr 1],
    ![.inl (10,true),.inl (2,true),.inr 0],
    ![.inr 4,.inl (6,true),.inl (11,false)],
    ![.inl (11,true),.inl (9,true),.inl (12,false)],
    ![.inl (12,true),.inr 2,.inr 3]] d.1 d.2

def coordinates : D ≃ Slot where
  toFun := toSlot
  invFun := ofSlot
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def slotRotation : Equiv.Perm Slot where
  toFun d := (d.1,d.2+1)
  invFun d := (d.1,d.2-1)
  left_inv := by intro d; simp
  right_inv := by intro d; simp

def edgeFlip : Equiv.Perm Interior where
  toFun d := (d.1,!d.2)
  invFun d := (d.1,!d.2)
  left_inv := by rintro ⟨e,b⟩;cases b <;> rfl
  right_inv := by rintro ⟨e,b⟩;cases b <;> rfl

def piece : OpenTangleData Vertex Interior (Fin 7) where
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
theorem piece_rotate (d : D) : coordinates (piece.rho d) = rotate (coordinates d) := by
  simp [piece,Equiv.trans_apply,slotRotation,rotate]
theorem internal_flip : ∀ i : Interior,
    diagram.flip (coordinates (.inl i)) = some (coordinates (.inl (edgeFlip i))) := by
  decide +kernel
theorem boundary_flip : ∀ p : Fin 7, diagram.flip (coordinates (.inr p)) = none := by
  decide +kernel

local instance boundaryDecidable (d : D) : Decidable (Boundary d) := by
  cases d with
  | inl _ => exact isFalse id
  | inr _ => exact isTrue trivial

theorem boundary_return (p : Fin 7) : returnCode piece p = p+1 := by
  have finite : ∀ p : Fin 7, ∃ n : Fin 5, 0 < n.val ∧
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
  change boundaryCoordinate Interior (Fin 7)
    (nextHitPerm (openPhi piece) Boundary ⟨.inr p,trivial⟩) = p+1
  rw [hr]
  rfl

theorem connected : (sideMultigraph piece).Connected := by
  have parent : ∀ v : Vertex, v ≠ 0 → ∃ i : Interior,
      piece.interiorVert i = v ∧
        (piece.interiorVert (piece.interiorAlpha i)).val < v.val := by decide +kernel
  have reach (v : Vertex) : (sideMultigraph piece).Reach 0 v := by
    induction hn : v.val using Nat.strong_induction_on generalizing v with
    | h n ih =>
      by_cases hv : v = 0
      · subst v; exact .refl
      obtain ⟨i,hi,hlt⟩ := parent v hv
      have earlier := ih _ (hlt.trans_le hn.le) _ rfl
      apply earlier.tail
      refine ⟨sideEdgeOf piece i,not_false,?_⟩
      have ends := sideMultigraph_ends piece i
      rw [hi] at ends
      exact ends.symm
  intro v w
  exact (Multigraph.reach_symm (reach v)).trans (reach w)

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (root : G.Dart)
  (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
  (closing : Closings data root)
local instance patchEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

def deleted : Finset V := Finset.univ.image (vertex data root)
abbrev keep := deletedSideKeep (deleted data root)

theorem keep_iff (v : V) : keep data root v ↔
    (realization data root cubic closing).imageSide v := by
  simp [keep,deletedSideKeep,deletedRegionKeep,deleted,Realization.imageSide,
    L0WiredCapTrace.realization]

omit [Fintype V] [DecidableRel G.Adj] in
theorem vertex_kept (v : Vertex) : keep data root (vertex data root v) := by
  simp [keep,deletedSideKeep,deletedRegionKeep,deleted]

def rawDart (d : D) : G.Dart := dart data root (coordinates d)

theorem dart_kept (d : D) : keep data root (rawDart data root d).fst := by
  rw [rawDart,dart_fst]
  exact vertex_kept data root _

def insideRoot : RetainedDart data.toRotationSystem (keep data root) :=
  ⟨rawDart data root (.inr 0),dart_kept data root _⟩

def vertices (injective : Function.Injective (vertex data root)) :
    Vertex ≃ {v // keep data root v} :=
  Equiv.ofBijective (fun v => ⟨vertex data root v,vertex_kept data root v⟩) ⟨by
    intro a b h
    exact injective (congrArg Subtype.val h),by
    intro v
    obtain ⟨w,hw⟩ := (keep_iff data root cubic closing v.val).mp v.property
    exact ⟨w,Subtype.ext hw⟩⟩

def darts (injective : Function.Injective (vertex data root)) :
    D ≃ RetainedDart data.toRotationSystem (keep data root) :=
  Equiv.ofBijective (fun d => ⟨rawDart data root d,dart_kept data root d⟩) ⟨by
    intro a b h
    apply coordinates.injective
    exact (realization data root cubic closing).dart_injective injective (congrArg Subtype.val h),by
    intro d
    obtain ⟨v,hv⟩ := (keep_iff data root cubic closing d.val.fst).mp d.property
    obtain ⟨s,hs⟩ := dart_surjective_at data root cubic v d.val hv.symm
    refine ⟨coordinates.symm (v,s),Subtype.ext ?_⟩
    simpa only [rawDart,Equiv.apply_symm_apply] using hs⟩

def occurrence (injective : Function.Injective (vertex data root))
    (exposed : ∀ p : Realization.Unpaired (P := diagram),
      ¬ (realization data root cubic closing).imageSide
        ((realization data root cubic closing).dart p.val).snd) :
    OpenTangleIsomorphism.Iso piece
      (ofVertexSide data.toRotationSystem (keep data root) (insideRoot data root)) := by
  apply OpenTangleIsomorphism.ofRetainedDarts piece data.toRotationSystem (keep data root)
    (insideRoot data root) (vertices data root cubic closing injective)
    (darts data root cubic closing injective)
  · intro i
    have reversed := dart_flip data root cubic closing _ _ (internal_flip i)
    apply (keep_iff data root cubic closing _).mpr
    refine ⟨(coordinates (.inl (edgeFlip i))).1,?_⟩
    exact (dart_fst data root _).symm.trans
      (congrArg (fun d : G.Dart => d.fst) reversed).symm
  · intro p kept
    exact exposed ⟨coordinates (.inr p),boundary_flip p⟩
      ((keep_iff data root cubic closing _).mp kept)
  · intro i
    exact (dart_flip data root cubic closing _ _ (internal_flip i)).symm
  · intro d
    apply Subtype.ext
    exact (piece_vert d) ▸ (dart_fst data root (coordinates d)).symm
  · intro d
    apply Subtype.ext
    change dart data root (coordinates (piece.rho d)) =
      data.vertexRotation (dart data root (coordinates d))
    rw [piece_rotate]
    exact dart_rotate data root cubic _

theorem actual_connected (injective : Function.Injective (vertex data root))
    (exposed : ∀ p : Realization.Unpaired (P := diagram),
      ¬ (realization data root cubic closing).imageSide
        ((realization data root cubic closing).dart p.val).snd) :
    (G.induce {v | keep data root v}).Connected := by
  have h := OpenTangleVertexSideReturn.induce_connected data.toRotationSystem
    (keep data root) (insideRoot data root)
    ((occurrence data root cubic closing injective exposed).connected connected)
  simpa only [GoertzelV24SimpleGraphFaceDualConnectedness.rotationPrimalGraph_toRotationSystem_eq]
    using h

end
end Mettapedia.GraphTheory.FourColor.L0WiredCapPatch
