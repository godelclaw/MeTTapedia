import Mettapedia.GraphTheory.FourColor.L0SingleFaceEndWord
import Mettapedia.GraphTheory.FourColor.OpenTangleVertexOccurrence

/-! # Restricting the same field to the seven-port end exterior

Only the original outside vertices remain in this exterior. Their colours
are read from the supplied six-port field. A single marked end face fixes
the complete seven-port word. The occurrence, edge reversal and field
restriction use the same dart coordinates.
-/

namespace Mettapedia.GraphTheory.FourColor.L0QuadrilateralEndField

open Equiv Color
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24RotationCutDartDecomposition GoertzelV24DeletedRegionRotationSplice
open GoertzelV24ComplementaryShoreBoundaryOrder GoertzelV24TwoEdgeCutMinimality
open GoertzelV24VertexSideReassembly
open FullereneL0ColourContract FullereneL0Geometry PhysicalForkCodeFaces
open PortTangleKempeRestriction
open GoertzelV24FaceOrbitIncidence L0MinimumMarkedRegion L0MinimumEndFaces
open L0SewnCircuitCount (source outside)
open scoped Matrix

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  (O : OpenTangleData V I (Fin 6))

abbrev RS := L0QuadrilateralEndGeometry.target O
abbrev keep := deletedRegionKeep (L0QuadrilateralEndGeometry.deleted O)

theorem core_inside (v : Fin 8) : L0QuadrilateralEndGeometry.keep O (.inr v) := by
  apply (L0QuadrilateralEndGeometry.keep_iff O _).mpr
  refine ⟨⟨v.val,by have := v.isLt; omega⟩,?_⟩
  fin_cases v <;> rfl

def raw (c : Coloring (outside O)) (d : (RS O).D) : Color :=
  Sum.elim c.color (newField (word c) (fun _ => 0)).color (composeDartEquiv.symm d)

theorem raw_left (c : Coloring (outside O)) (d : I ⊕ Fin 6) :
    raw O c (composeDartEquiv (.inl d))=c.color d := by
  simp only [raw,Equiv.symm_apply_apply,Sum.elim_inl]

theorem raw_alpha (c : Coloring (outside O)) (d : (RS O).D) :
    raw O c ((RS O).alpha d)=raw O c d := by
  rcases d with (i | j) | (p | q)
  · exact c.invariant i
  · exact (newField (word c) (fun _ => 0)).invariant j
  · rfl
  · rfl

theorem outside_coordinates (d : (RS O).D) (retained : keep O ((RS O).vertOf d)) :
    ∃ x : I ⊕ Fin 6, d=composeDartEquiv (.inl x) := by
  obtain ⟨x|x,rfl⟩ := composeDartEquiv.surjective d
  · exact ⟨x,rfl⟩
  · apply False.elim
    apply retained
    rw [OpenTangleClosedWitness.sewnOpen_vert]
    simpa only [Sum.elim_inr,Function.comp_apply,L0QuadrilateralEndGeometry.keep,
      deletedSideKeep,deletedRegionKeep,not_not] using core_inside O (pentagons.vertOf x)

variable (outer : RetainedDart (RS O) (keep O))

abbrev shore := ofVertexSide (RS O) (keep O) outer
abbrev ShoreD := InternalDart (RS O) (keep O) ⊕ BoundaryDart (RS O) (keep O)

def ambient (d : ShoreD O) : (RS O).D :=
  ((retainedDartEquivInternalSumBoundary (RS O) (keep O)).symm d).val

theorem ambient_injective : Function.Injective (ambient O) :=
  Subtype.val_injective.comp (retainedDartEquivInternalSumBoundary (RS O) (keep O)).symm.injective

theorem ambient_vertex (d : ShoreD O) :
    ((ofOpenTangleData (shore O outer)).vert d).val=(RS O).vertOf (ambient O d) := by
  cases d <;> rfl

def field (c : Coloring (outside O)) : Coloring (ofOpenTangleData (shore O outer)) where
  color d := raw O c (ambient O d)
  invariant i := raw_alpha O c i.val.val

theorem field_proper (c : Coloring (outside O)) (proper : IsProper c) :
    IsProper (field O outer c) := by
  have coords (d : ShoreD O) : ∃ x : I ⊕ Fin 6, ambient O d=composeDartEquiv (.inl x) :=
    outside_coordinates O _ ((retainedDartEquivInternalSumBoundary (RS O) (keep O)).symm d).property
  refine ⟨?_,?_⟩
  · intro d
    obtain ⟨x,hx⟩ := coords d
    change raw O c (ambient O d)≠0
    rw [hx,raw_left]
    exact proper.1 x
  · intro d e same ne
    obtain ⟨x,hx⟩ := coords d
    obtain ⟨y,hy⟩ := coords e
    have vertex := congrArg Subtype.val same
    rw [ambient_vertex,ambient_vertex,hx,hy] at vertex
    simp only [OpenTangleClosedWitness.sewnOpen_vert,Sum.elim_inl,
      Function.comp_apply] at vertex
    change raw O c (ambient O d)≠raw O c (ambient O e)
    rw [hx,hy,raw_left,raw_left]
    exact proper.2 x y (Sum.inl.inj vertex) (fun eq =>
      ne (ambient_injective O (hx.trans ((congrArg (fun z => composeDartEquiv (.inl z)) eq).trans hy.symm))))

section Occurrence
variable (cubic : Cubic3 (RS O)) (simple : Function.Injective (RS O).endpoints)
  (period : ((RS O).phi^5) (L0QuadrilateralEndGeometry.coreDart O (.inr 0))=
    L0QuadrilateralEndGeometry.coreDart O (.inr 0))
  (injective : Function.Injective (L0QuadrilateralEndGeometry.vertex O))
  (exposed : ∀ p : PartialCubicDartSeparation.Realization.Unpaired
      (P := L0QuadrilateralEndGeometry.diagram),
    ¬ (L0QuadrilateralEndGeometry.realization O cubic simple period).imageSide
      ((L0QuadrilateralEndGeometry.realization O cubic simple period).dart p.val).snd)

abbrev occurrence := L0QuadrilateralEndGeometry.occurrence O cubic simple period injective exposed
abbrev ports := OpenTangleVertexOccurrence.ports (RS O)
  (L0QuadrilateralEndGeometry.deleted O) (L0QuadrilateralEndGeometry.insideRoot O)
  L0QuadrilateralEndGeometry.openPiece (occurrence O cubic simple period injective exposed)
abbrev root := (ports O cubic simple period injective exposed 0).val

theorem occurrence_boundary (p : Fin 7) :
    ((occurrence O cubic simple period injective exposed).boundary p).val.val=
      L0QuadrilateralEndGeometry.rawDart O (.inr p) := by
  rfl

abbrev exterior := reindexed (ofOpenTangleData
  (shore O (root O cubic simple period injective exposed)))
  (ports O cubic simple period injective exposed)

def indexed (c : Coloring (outside O)) :
    Coloring (exterior O cubic simple period injective exposed) where
  color d := (field O (root O cubic simple period injective exposed) c).color
    (Sum.map id (ports O cubic simple period injective exposed) d)
  invariant i := (field O (root O cubic simple period injective exposed) c).invariant i

theorem indexed_proper (c : Coloring (outside O)) (proper : IsProper c) :
    IsProper (indexed O cubic simple period injective exposed c) := by
  have h := field_proper O (root O cubic simple period injective exposed) c proper
  refine ⟨fun d => h.1 _,fun d e same ne => h.2 _ _ same ?_⟩
  exact (Sum.map_injective.mpr ⟨Function.injective_id,
    (ports O cubic simple period injective exposed).injective⟩).ne ne

theorem indexed_word (c : Coloring (outside O)) (p : Fin 7) :
    word (indexed O cubic simple period injective exposed c) p=
      raw O c (L0QuadrilateralEndGeometry.rawDart O (.inr p)) := by
  change raw O c ((ports O cubic simple period injective exposed p).val.val)=_
  have alpha := complementBoundaryAlphaEquiv_symm_val (RS O)
    (L0QuadrilateralEndGeometry.deleted O)
    ((occurrence O cubic simple period injective exposed).boundary p)
  change (ports O cubic simple period injective exposed p).val.val=
    (RS O).alpha (((occurrence O cubic simple period injective exposed).boundary p).val.val) at alpha
  rw [alpha,raw_alpha,occurrence_boundary]

private def coreLabel (v : Fin 8) : Fin 11 := ⟨v.val,by have := v.isLt; omega⟩

private theorem core_vertex (v : Fin 8) :
    L0QuadrilateralEndGeometry.vertex O (coreLabel v)=.inr v := by
  fin_cases v <;> rfl

include injective in
private theorem end_not_core (i : Fin 3) (v : Fin 8) :
    (RS O).vertOf (L0QuadrilateralEndGeometry.base O ⟨8+i.val,by have := i.isLt; omega⟩)≠.inr v := by
  intro same
  have eq : L0QuadrilateralEndGeometry.vertex O ⟨8+i.val,by have := i.isLt; omega⟩=
      L0QuadrilateralEndGeometry.vertex O (coreLabel v) := same.trans (core_vertex O v).symm
  have h := congrArg Fin.val (injective eq)
  have := v.isLt
  dsimp only [coreLabel] at h
  omega

private theorem rho_left (x : I ⊕ Fin 6) :
    (RS O).rho (composeDartEquiv (.inl x))=composeDartEquiv (.inl (O.rho x)) := by
  change composeDartEquiv ((Equiv.sumCongr O.rho pentagons.rho)
    (composeDartEquiv.symm (composeDartEquiv (.inl x))))=_
  rw [Equiv.symm_apply_apply]
  rfl

private theorem old_rho_left (x : I ⊕ Fin 6) :
    (source O).rho (composeDartEquiv (.inl x))=composeDartEquiv (.inl (O.rho x)) := by
  change composeDartEquiv ((Equiv.sumCongr O.rho tree.rho)
    (composeDartEquiv.symm (composeDartEquiv (.inl x))))=_
  rw [Equiv.symm_apply_apply]
  rfl

private theorem common_step (x : I ⊕ Fin 6)
    (noncore : ∀ v : Fin 8,
      (RS O).vertOf ((RS O).alpha (composeDartEquiv (.inl (O.rho x))))≠.inr v) :
    ∃ y : I ⊕ Fin 6,
      (RS O).alpha (composeDartEquiv (.inl (O.rho x)))=composeDartEquiv (.inl y) ∧
      (source O).alpha (composeDartEquiv (.inl (O.rho x)))=composeDartEquiv (.inl y) := by
  cases eq : O.rho x with
  | inl i => exact ⟨.inl (O.interiorAlpha i),rfl,rfl⟩
  | inr p =>
    exfalso
    apply noncore (pentagons.boundaryVert p)
    rw [eq]
    rfl

include injective in
theorem common_bases : ∀ i : Fin 3, ∃ x : I ⊕ Fin 6,
    L0QuadrilateralEndGeometry.base O ⟨8+i.val,by have := i.isLt; omega⟩=
      composeDartEquiv (.inl x) ∧
    L0SingleFaceEndWord.base O i=composeDartEquiv (.inl x) := by
  have first : ∃ x : I ⊕ Fin 6,
      L0QuadrilateralEndGeometry.base O 9=composeDartEquiv (.inl x) ∧
      L0SingleFaceEndWord.base O 1=composeDartEquiv (.inl x) := by
    apply common_step O (.inr 0)
    intro v
    rw [← rho_left]
    have h := end_not_core O injective 1 v
    change (RS O).vertOf (L0QuadrilateralEndGeometry.base O 9)≠.inr v at h
    exact h
  have second : ∃ x : I ⊕ Fin 6,
      L0QuadrilateralEndGeometry.base O 10=composeDartEquiv (.inl x) ∧
      L0SingleFaceEndWord.base O 2=composeDartEquiv (.inl x) := by
    obtain ⟨x,newEq,oldEq⟩ := first
    have newStep : L0QuadrilateralEndGeometry.base O 10=
        (RS O).alpha (composeDartEquiv (.inl (O.rho x))) := by
      change (RS O).alpha ((RS O).rho (L0QuadrilateralEndGeometry.base O 9))=_
      rw [newEq,rho_left]
    have oldStep : L0SingleFaceEndWord.base O 2=
        (source O).alpha (composeDartEquiv (.inl (O.rho x))) := by
      change (source O).alpha ((source O).rho (L0SingleFaceEndWord.base O 1))=_
      rw [oldEq,old_rho_left]
    obtain ⟨y,newY,oldY⟩ := common_step O x (by
      rw [← newStep]
      exact end_not_core O injective 2)
    exact ⟨y,newStep.trans newY,oldStep.trans oldY⟩
  intro i
  fin_cases i
  · exact ⟨.inr 0,rfl,rfl⟩
  · exact first
  · exact second

include injective in
theorem raw_port_reading (initial : Coloring (outside O)) (baseFace : OrbitFace (source O))
    (w : Witness O initial baseFace) (p : Fin 7) :
    raw O w.field (L0QuadrilateralEndGeometry.rawDart O (.inr p))=
      L0SingleFaceEndWord.jointWord O w.full p := by
  have path (i : Fin 3) :
      raw O w.field ((RS O).rho ((RS O).rho
        (L0QuadrilateralEndGeometry.base O ⟨8+i.val,by have := i.isLt; omega⟩)))=
      w.full ((source O).edgeOf ((source O).rho ((source O).rho
        (L0SingleFaceEndWord.base O i)))) := by
    obtain ⟨x,newEq,oldEq⟩ := common_bases O injective i
    rw [newEq,oldEq,rho_left,rho_left,old_rho_left,old_rho_left,raw_left]
    exact (w.read (.inl (O.rho (O.rho x)))).symm
  fin_cases p
  all_goals first
    | exact path 2
    | exact path 1
    | exact path 0
    | (change word w.field _=w.full (L0ClosedCycleSourceLift.observedEdge O (.inr _));
        exact (w.read (.inl (.inr _))).symm)

theorem supplied_word (initial : Coloring (outside O)) (baseFace : OrbitFace (source O))
    (w : Witness O initial baseFace) (oldCubic : Cubic3 (source O))
    (two : GoertzelV24OrbitFaceTwoSided.OrbitFacesTwoSided (source O))
    (single : w.faces={sector O 5}) :
    word (indexed O cubic simple period injective exposed w.field)=
      L0QuadrilateralEndRepair.squareWord := by
  calc
    _=L0SingleFaceEndWord.jointWord O w.full := by
      funext p
      rw [indexed_word,raw_port_reading O injective initial baseFace w p]
    _=L0QuadrilateralEndRepair.squareWord :=
      L0SingleFaceEndWord.single_face_word O initial baseFace w oldCubic two single

end Occurrence
end
end Mettapedia.GraphTheory.FourColor.L0QuadrilateralEndField
