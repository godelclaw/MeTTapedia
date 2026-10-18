import Mettapedia.GraphTheory.FourColor.L0QuadrilateralEndRepair
import Mettapedia.GraphTheory.FourColor.FullereneL0Geometry
import Mettapedia.GraphTheory.FourColor.PartialCubicDartSevenBoundary
import Mettapedia.GraphTheory.FourColor.PartialCubicDartNormalForm
import Mettapedia.GraphTheory.FourColor.PartialCubicDartRoutes
import Mettapedia.GraphTheory.FourColor.GoertzelV24RotationSystemPrimalGraphBacking
import Mettapedia.GraphTheory.FourColor.OpenTangleVertexOccurrence
import Mettapedia.GraphTheory.FourColor.L0NativeEndFaces

/-! # Recognizing the square-end patch in the larger embedded map

The two literal pentagons and the five-step period of their end face
determine the third pentagon and every recorded dart reversal. Girth five
separates the eleven actual vertices. Internal-six connectivity then forces
all seven remaining darts to leave the patch.
-/

namespace Mettapedia.GraphTheory.FourColor.L0QuadrilateralEndGeometry

open _root_.SimpleGraph SimpleGraphDartRotation PhysicalForkCodeFaces
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24RotationSystemPrimalGraphBacking GoertzelV24FaceDualConnectedness
open PartialCubicDartSeparation
open FullereneL0ColourContract FullereneL0Geometry
open GoertzelV24RotationCutDartDecomposition GoertzelV24DeletedRegionRotationSplice
open GoertzelV24PortTangleGluing GoertzelV24ComplementaryShoreBoundaryOrder

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

abbrev Slot := Fin 11 × Fin 3

def rotate (d : Slot) : Slot := (d.1,d.2+1)
def flip (s : Slot) : Option Slot :=
  match L0QuadrilateralEndRepair.coordinates.symm s with
  | .inl (e,b) => some (L0QuadrilateralEndRepair.coordinates (.inl (e,!b)))
  | .inr _ => none

def diagram : Diagram (Fin 11) where
  rotate := rotate
  flip := flip
  flip_reverse := by decide +kernel

private theorem separated : ∀ u v : Fin 11, u≠v → ∀ s : Fin 3,
    diagram.separatesWith diagram.girthApart 3 (u,0) (v,s) = true := by
  decide +kernel

def openPiece : OpenTangleData (Fin 11) L0QuadrilateralEndRepair.Interior (Fin 7) where
  interiorVert i := L0QuadrilateralEndRepair.vertex (.inl i)
  boundaryVert p := L0QuadrilateralEndRepair.vertex (.inr p)
  interiorAlpha := internalFlip 13
  interiorAlpha_involutive := by rintro ⟨e,b⟩;cases b <;> rfl
  interiorAlpha_fixfree := L0QuadrilateralEndRepair.piece.alpha_fixfree
  rho := (L0QuadrilateralEndRepair.coordinates.trans (nextSlot (Fin 11))).trans
    L0QuadrilateralEndRepair.coordinates.symm
  vert_rho := by decide +kernel
  interior_no_self_loops := L0QuadrilateralEndRepair.piece.no_self_loops
  outer := .inr 0

theorem open_reduct : ofOpenTangleData openPiece = L0QuadrilateralEndRepair.piece := by
  unfold ofOpenTangleData openPiece L0QuadrilateralEndRepair.piece
  congr 1
  funext d
  cases d <;> rfl

private theorem coordinates_rotate : ∀ d,
    L0QuadrilateralEndRepair.coordinates (openPiece.rho d) =
      rotate (L0QuadrilateralEndRepair.coordinates d) := by decide +kernel

private theorem internal_flip : ∀ i,
    flip (L0QuadrilateralEndRepair.coordinates (.inl i)) =
      some (L0QuadrilateralEndRepair.coordinates (.inl (openPiece.interiorAlpha i))) := by
  decide +kernel

private theorem boundary_flip : ∀ p : Fin 7,
    flip (L0QuadrilateralEndRepair.coordinates (.inr p)) = none := by decide +kernel

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  (O : OpenTangleData V I (Fin 6))

abbrev target := O.composeRotationSystem pentagons (Equiv.refl (Fin 6))

local instance targetAdj : DecidableRel (rotationPrimalGraph (target O)).Adj := Classical.decRel _

def outsideDart (p : Fin 6) : (target O).D := composeDartEquiv (.inl (.inr p))
def coreDart (d : NewD) : (target O).D := composeDartEquiv (.inr d)

def base (v : Fin 11) : (target O).D :=
  let R := (target O).rho
  let A := (target O).alpha
  if h : v.val<8 then coreDart O (newStar (⟨v.val,h⟩,if v=0 then 1 else 0))
  else ![outsideDart O 0,A (R (outsideDart O 0)),
    A (R (A (R (outsideDart O 0))))] ⟨v.val-8,by have := v.isLt; omega⟩

def reading (d : Slot) : (target O).D :=
  ![base O d.1,(target O).rho (base O d.1),
    (target O).rho ((target O).rho (base O d.1))] d.2

def vertex (v : Fin 11) : V ⊕ Fin 8 := (target O).vertOf (base O v)

theorem reading_vertex (d : Slot) : (target O).vertOf (reading O d) = vertex O d.1 := by
  rcases d with ⟨v,s⟩
  fin_cases s <;> simp [reading,vertex,(target O).vert_rho]

variable (cubic : Cubic3 (target O))
include cubic

theorem reading_rotate (d : Slot) : reading O (rotate d) = (target O).rho (reading O d) := by
  rcases d with ⟨v,s⟩
  fin_cases s
  · rfl
  · rfl
  · exact (cubic.cube (base O v)).symm

theorem reading_injective (v : Fin 11) : Function.Injective (fun s => reading O (v,s)) := by
  have first := cubic.moves (base O v)
  have second := cubic.moves ((target O).rho (base O v))
  have third : (target O).rho ((target O).rho (base O v)) ≠ base O v := by
    intro eq
    have next := congrArg (target O).rho eq
    rw [cubic.cube] at next
    exact first next.symm
  intro a b same
  fin_cases a <;> fin_cases b <;> simp only [reading] at same <;>
    first | rfl | exact (first same).elim | exact (first same.symm).elim |
      exact (second same).elim | exact (second same.symm).elim |
      exact (third same).elim | exact (third same.symm).elim

omit cubic in
/-- The facial period supplies the last closing edge of the trace. -/
theorem closing
    (period : ((target O).phi^5) (coreDart O (.inr 0)) = coreDart O (.inr 0)) :
    (target O).rho (base O 10) = outsideDart O 5 := by
  apply ((target O).phi^2).injective
  calc
    ((target O).phi^2) ((target O).rho (base O 10)) =
        ((target O).phi^5) (coreDart O (.inr 0)) := by rfl
    _ = coreDart O (.inr 0) := period
    _ = ((target O).phi^2) (outsideDart O 5) := by rfl

theorem reading_flip
    (period : ((target O).phi^5) (coreDart O (.inr 0)) = coreDart O (.inr 0))
    (d e : Slot) (known : flip d = some e) :
    (target O).alpha (reading O d) = reading O e := by
  have last := closing O period
  rcases d with ⟨v,s⟩
  fin_cases v <;> fin_cases s <;> simp only [flip] at known
  all_goals first | contradiction | cases Option.some.inj known
  all_goals dsimp only [L0QuadrilateralEndRepair.coordinates,L0QuadrilateralEndRepair.slot]
  all_goals try first | rfl | exact last | exact last.symm
  all_goals try (change (target O).alpha ((target O).rho (base O 10)) = _; rw [last]; rfl)
  all_goals simp [reading,base,L0QuadrilateralEndRepair.slot,(target O).alpha_involutive]

variable (simple : Function.Injective (target O).endpoints)
  (period : ((target O).phi^5) (coreDart O (.inr 0)) = coreDart O (.inr 0))

def realization : Realization diagram (rotationPrimalGraph (target O)) where
  vertex := vertex O
  dart d := primalDartEquiv (target O) simple (reading O d)
  fst d := (primalDartEquiv_fst _ _ _).trans (reading_vertex O d)
  slots_injective v := (primalDartEquiv _ simple).injective.comp (reading_injective O cubic v)
  slots_surjective v d atVertex := by
    let x := (primalDartEquiv (target O) simple).symm d
    have same : (target O).vertOf x = (target O).vertOf (base O v) := by
      rw [primalDartEquiv_symm_fst]
      exact atVertex
    rcases cubic.fiber (base O v) x same with h | h | h
    · exact ⟨0,(congrArg (primalDartEquiv (target O) simple) h.symm).trans
        ((primalDartEquiv (target O) simple).apply_symm_apply d)⟩
    · exact ⟨1,(congrArg (primalDartEquiv (target O) simple) h.symm).trans
        ((primalDartEquiv (target O) simple).apply_symm_apply d)⟩
    · exact ⟨2,(congrArg (primalDartEquiv (target O) simple) h.symm).trans
        ((primalDartEquiv (target O) simple).apply_symm_apply d)⟩
  rotation := (graphData (target O) simple).vertexRotation
  rotate_eq d := (congrArg (primalDartEquiv (target O) simple)
    (reading_rotate O cubic d)).trans (primalDartEquiv_rho _ _ _)
  flip_eq d e known := by
    rw [← primalDartEquiv_alpha,reading_flip O cubic period d e known]

include simple period in
theorem vertex_injective
    (triangles : Realization.TriangleFree (G := rotationPrimalGraph (target O)))
    (squares : Realization.FourCycleFree (G := rotationPrimalGraph (target O))) :
    Function.Injective (vertex O) := by
  let F := realization O cubic simple period
  intro u v same
  by_contra ne
  obtain ⟨s,hs⟩ := F.slots_surjective v (F.dart (u,0)) ((F.fst _).trans same)
  exact F.separatesWith_sound diagram.girthApart
    (fun _ _ h => F.girthApart_sound triangles squares h) (separated u v ne s) hs.symm

def portCoordinates : Fin 7 ≃ Realization.Unpaired (P := diagram) where
  toFun p := ⟨L0QuadrilateralEndRepair.coordinates (.inr p),by
      revert p
      decide +kernel⟩
  invFun p := match L0QuadrilateralEndRepair.coordinates.symm p.val with
    | .inr q => q
    | .inl _ => 0
  left_inv := by decide +kernel
  right_inv := by
    rintro ⟨⟨v,s⟩,h⟩
    fin_cases v <;> fin_cases s <;> simp only [diagram,flip] at h
    all_goals first | contradiction | rfl

include simple period in
/-- Internal-six geometry supplies every injectivity and exposure guard
from the actual three facial pentagons. No patch occurrence is an input. -/
theorem recognized
    (regular : (rotationPrimalGraph (target O)).IsRegularOfDegree 3)
    (internal : CubicDualInternallySixConnected (rotationPrimalGraph (target O)))
    (room : 17 ≤ Fintype.card (V ⊕ Fin 8)) :
    Function.Injective (vertex O) ∧
      ∀ p : Realization.Unpaired (P := diagram),
        ¬ (realization O cubic simple period).imageSide
          ((realization O cubic simple period).dart p.val).snd := by
  have girth := Realization.girth_of_cyclicallyFive (graphData (target O) simple)
    regular internal.1 (by omega)
  have injective := vertex_injective O cubic simple period girth.1 girth.2
  refine ⟨injective,?_⟩
  exact (realization O cubic simple period).unpaired_leaves_of_internalSix injective
    (by rw [← Fintype.card_congr portCoordinates]; rfl) (by decide) (by decide)
    (by simpa using room) regular internal

omit cubic

def deleted : Finset (V ⊕ Fin 8) := Finset.univ.image (vertex O)
abbrev keep := deletedSideKeep (deleted O)

theorem keep_iff (v : V ⊕ Fin 8) : keep O v ↔ ∃ w, vertex O w = v := by
  simp [keep,deletedSideKeep,deletedRegionKeep,deleted]

def rawDart (d : L0QuadrilateralEndRepair.D) : (target O).D :=
  reading O (L0QuadrilateralEndRepair.coordinates d)

theorem rawDart_kept (d : L0QuadrilateralEndRepair.D) :
    keep O ((target O).vertOf (rawDart O d)) :=
  (keep_iff O _).mpr ⟨(L0QuadrilateralEndRepair.coordinates d).1,(reading_vertex O _).symm⟩

def insideRoot : RetainedDart (target O) (keep O) := ⟨rawDart O (.inr 0),rawDart_kept O _⟩

def vertices (injective : Function.Injective (vertex O)) : Fin 11 ≃ {v // keep O v} :=
  Equiv.ofBijective (fun v => ⟨vertex O v,(keep_iff O _).mpr ⟨v,rfl⟩⟩) ⟨by
    intro a b h
    exact injective (congrArg Subtype.val h),by
    intro v
    obtain ⟨w,hw⟩ := (keep_iff O _).mp v.property
    exact ⟨w,Subtype.ext hw⟩⟩

def darts (injective : Function.Injective (vertex O)) :
    L0QuadrilateralEndRepair.D ≃ RetainedDart (target O) (keep O) :=
  Equiv.ofBijective (fun d => ⟨rawDart O d,rawDart_kept O d⟩) ⟨by
    intro a b h
    apply L0QuadrilateralEndRepair.coordinates.injective
    apply (realization O cubic simple period).dart_injective injective
    exact congrArg (primalDartEquiv (target O) simple) (congrArg Subtype.val h),by
    intro d
    obtain ⟨v,hv⟩ := (keep_iff O _).mp d.property
    have same : (target O).vertOf d.val = (target O).vertOf (base O v) := hv.symm
    rcases cubic.fiber (base O v) d.val same with h | h | h
    · refine ⟨L0QuadrilateralEndRepair.coordinates.symm (v,0),Subtype.ext ?_⟩
      simpa [rawDart,reading] using h.symm
    · refine ⟨L0QuadrilateralEndRepair.coordinates.symm (v,1),Subtype.ext ?_⟩
      simpa [rawDart,reading] using h.symm
    · refine ⟨L0QuadrilateralEndRepair.coordinates.symm (v,2),Subtype.ext ?_⟩
      simpa [rawDart,reading] using h.symm⟩

def occurrence (injective : Function.Injective (vertex O))
    (exposed : ∀ p : Realization.Unpaired (P := diagram),
      ¬ (realization O cubic simple period).imageSide
        ((realization O cubic simple period).dart p.val).snd) :
    OpenTangleIsomorphism.Iso openPiece
      (ofVertexSide (target O) (keep O) (insideRoot O)) := by
  apply OpenTangleIsomorphism.ofRetainedDarts openPiece (target O) (keep O)
    (insideRoot O) (vertices O injective) (darts O cubic simple period injective)
  · intro i
    have reversed := reading_flip O cubic period _ _ (internal_flip i)
    change keep O ((target O).vertOf ((target O).alpha
      (reading O (L0QuadrilateralEndRepair.coordinates (.inl i)))))
    rw [reversed]
    exact rawDart_kept O _
  · intro p kept
    apply exposed ⟨L0QuadrilateralEndRepair.coordinates (.inr p),boundary_flip p⟩
    exact (keep_iff O _).mp kept
  · intro i
    exact (reading_flip O cubic period _ _ (internal_flip i)).symm
  · intro d
    apply Subtype.ext
    change vertex O (openPiece.vertOf d) = (target O).vertOf (rawDart O d)
    have model : openPiece.vertOf d = (L0QuadrilateralEndRepair.coordinates d).1 :=
      (congrArg (fun T : PortTangle _ _ _ => T.vert d) open_reduct).trans
        (L0QuadrilateralEndRepair.coordinates_vertex d)
    rw [model]
    exact (reading_vertex O _).symm
  · intro d
    apply Subtype.ext
    change reading O (L0QuadrilateralEndRepair.coordinates (openPiece.rho d)) =
      (target O).rho (reading O (L0QuadrilateralEndRepair.coordinates d))
    rw [coordinates_rotate]
    exact reading_rotate O cubic _

include cubic simple period in
theorem actual_occurrence
    (regular : (rotationPrimalGraph (target O)).IsRegularOfDegree 3)
    (internal : CubicDualInternallySixConnected (rotationPrimalGraph (target O)))
    (room : 17 ≤ Fintype.card (V ⊕ Fin 8)) :
    Nonempty (OpenTangleIsomorphism.Iso openPiece
      (ofVertexSide (target O) (keep O) (insideRoot O))) := by
  obtain ⟨injective,exposed⟩ := recognized O cubic simple period regular internal room
  exact ⟨occurrence O cubic simple period injective exposed⟩

/-- The original graph needs face length at least five. Its reduced end
may be a quadrilateral; the face-size transport supplies the period used
by the actual occurrence theorem above. -/
theorem period_of_reduced_end_four
    (code : L0ShoreBoundary.shoreReturn O (Equiv.refl (Fin 6))=L0ShoreBoundary.cycle⁻¹)
    (four : ((O.composeRotationSystem tree (Equiv.refl (Fin 6))).faceOrbit
      (composeDartEquiv (.inl (.inr 5)))).card=4) :
    ((target O).phi^5) (coreDart O (.inr 0)) = coreDart O (.inr 0) := by
  have change := L0NativeEndFaces.perimeter_change O (Equiv.refl (Fin 6)) code 5
  have size : ((target O).faceOrbit (outsideDart O 5)).card=5 := by
    calc
      _ = ((O.composeRotationSystem tree (Equiv.refl (Fin 6))).faceOrbit
        (composeDartEquiv (.inl (.inr 5)))).card + L0NativeEndFaces.increment 5 := change
      _ = 5 := by rw [four]; simp [L0NativeEndFaces.increment]
  have same : (target O).phi.SameCycle (outsideDart O 5) (coreDart O (.inr 0)) :=
    ⟨(2 : Int),by rw [show (2 : Int)=(2 : Nat) from rfl,zpow_natCast]; rfl⟩
  have rootSize : ((target O).faceOrbit (coreDart O (.inr 0))).card=5 := by
    rw [← (target O).faceOrbit_eq_of_sameCycle same]
    exact size
  have period := (GoertzelV24OrbitFaceCyclicOrder.phi_isCycleOn_faceOrbit (target O)
    (coreDart O (.inr 0))).pow_card_apply ((target O).mem_faceOrbit_self _)
  simpa only [rootSize] using period

end
end Mettapedia.GraphTheory.FourColor.L0QuadrilateralEndGeometry
