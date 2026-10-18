import Mettapedia.GraphTheory.FourColor.L0MinimumEndFaces
import Mettapedia.GraphTheory.FourColor.L0QuadrilateralEndGeometry

/-! # The actual joint word at a single marked end face

When the marked region is one face, every edge of that face belongs to
the same red/blue component. Proper cubic stars then force purple on
each third edge. The four unchanged middle ports and the first three
outgoing end edges therefore read the complete seven-port repair word.
All observations use the supplied source field, without recolouring or
an independent choice of boundary values.
-/

namespace Mettapedia.GraphTheory.FourColor.L0SingleFaceEndWord

open Color Equiv Equiv.Perm
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24FaceOrbitIncidence GoertzelV24OrbitFaceTwoSided
open GoertzelV24FaceDualConnectedness GoertzelV24TwoEdgeCutMinimality
open PhysicalForkCodeFaces FullereneL0ColourContract
open NestedKempeRegionExchange L0MinimumMarkedRegion L0MinimumEndFaces
open L0SewnCircuitCount (source outside)
open L0ClosedCycleSourceLift (observedEdge)
open scoped Matrix

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private theorem purple_third : ∀ a b c : Color, ProperColorTriple a b c →
    (a=red ∨ a=blue) → (b=red ∨ b=blue) → c=purple := by
  decide +kernel

section Stars
variable {A E : Type} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]
  (RS : RotationSystem A E) (cubic : Cubic3 RS)
  (C : RS.EdgeColoring Color) (tait : RS.IsTaitEdgeColoring C)

private theorem colour_ne {a b : RS.D} (same : RS.vertOf a=RS.vertOf b) (ne : a≠b) :
    C (RS.edgeOf a)≠C (RS.edgeOf b) := by
  apply C.valid
  apply RS.edgeAdjacencyGraph_adj_iff.mpr
  refine ⟨?_,RS.vertOf a,?_,?_⟩
  · intro eq
    exact ne (RS.edgeOf_injOn_dartsAt (RS.vertOf a)
      (by simp [RotationSystem.dartsAt]) (by simp [RotationSystem.dartsAt,same]) eq)
  · exact RS.mem_endpoints_iff.mpr ⟨a,RS.mem_dartsOn.mpr rfl,rfl⟩
  · exact RS.mem_endpoints_iff.mpr ⟨b,RS.mem_dartsOn.mpr rfl,same.symm⟩

include cubic tait in
theorem purple_at_third (d : RS.D)
    (first : C (RS.edgeOf d)=red ∨ C (RS.edgeOf d)=blue)
    (second : C (RS.edgeOf (RS.rho d))=red ∨ C (RS.edgeOf (RS.rho d))=blue) :
    C (RS.edgeOf (RS.rho (RS.rho d)))=purple := by
  have third : RS.rho (RS.rho d)≠d := by
    intro eq
    have h := congrArg RS.rho eq
    rw [cubic.cube] at h
    exact cubic.moves d h.symm
  exact purple_third _ _ _ ⟨tait _,tait _,tait _,
    colour_ne RS C (RS.vert_rho d).symm (cubic.moves d).symm,
    colour_ne RS C ((RS.vert_rho _).trans (RS.vert_rho d)).symm third.symm,
    colour_ne RS C (RS.vert_rho _).symm (cubic.moves _).symm⟩ first second

end Stars

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  (O : OpenTangleData V I (Fin 6))

def endRoot : (source O).D := composeDartEquiv (.inl (.inr 5))

def base : Fin 3 → (source O).D :=
  let R := (source O).rho
  let A := (source O).alpha
  let d : (source O).D := composeDartEquiv (.inl (.inr 0))
  ![d,A (R d),A (R (A (R d)))]

theorem outgoing_on_face (i : Fin 3) :
    (source O).rho (base O i)=((source O).phi^(i.val+2)) (endRoot O) := by
  fin_cases i <;> rfl

def reading (p : Fin 7) : (source O).D :=
  if h : p.val<4 then composeDartEquiv (.inl (.inr (⟨p.val+1,by omega⟩ : Fin 6)))
  else (source O).rho ((source O).rho (base O ⟨6-p.val,by have := p.isLt; omega⟩))

def jointWord (C : (source O).EdgeColoring Color) : Fin 7 → Color :=
  fun p => C ((source O).edgeOf (reading O p))

variable (initial : Coloring (outside O)) (baseFace : OrbitFace (source O))
  (w : Witness O initial baseFace)

include w in
theorem facial_red_blue (two : OrbitFacesTwoSided (source O))
    (single : w.faces={sector O 5}) (d : (source O).D)
    (face : dartOrbitFace (source O) d=sector O 5) :
    w.full ((source O).edgeOf d)=red ∨ w.full ((source O).edgeOf d)=blue := by
  have marked := (w.boundary d).mpr (Or.inl ⟨by simp [single,face],by
    have different := two d
    rw [face] at different
    simpa only [single,Finset.mem_singleton] using different.symm⟩)
  exact w.full.mem_bicoloredSet_of_mem_kempeComponentSet marked

include w in
theorem outgoing_purple (cubic : Cubic3 (source O))
    (two : OrbitFacesTwoSided (source O)) (single : w.faces={sector O 5}) :
    ∀ i : Fin 3, w.full ((source O).edgeOf ((source O).rho ((source O).rho (base O i))))=purple := by
  have rb (i : Fin 3) :
      w.full ((source O).edgeOf ((source O).rho (base O i)))=red ∨
      w.full ((source O).edgeOf ((source O).rho (base O i)))=blue := by
    apply facial_red_blue O initial baseFace w two single
    rw [outgoing_on_face]
    have preserved := dartOrbitFace_phi_iterate_eq (source O) (i.val+2) (endRoot O)
    simpa only [Equiv.Perm.coe_pow,endRoot,sector] using preserved
  have incoming (i : Fin 3) :
      w.full ((source O).edgeOf (base O i))=red ∨
      w.full ((source O).edgeOf (base O i))=blue := by
    fin_cases i
    · exact w.full.mem_bicoloredSet_of_mem_kempeComponentSet w.rootIn
    · change w.full ((source O).edgeOf ((source O).alpha ((source O).rho (base O 0))))=red ∨
        w.full ((source O).edgeOf ((source O).alpha ((source O).rho (base O 0))))=blue
      rw [(source O).edge_alpha]
      exact rb 0
    · change w.full ((source O).edgeOf ((source O).alpha ((source O).rho (base O 1))))=red ∨
        w.full ((source O).edgeOf ((source O).alpha ((source O).rho (base O 1))))=blue
      rw [(source O).edge_alpha]
      exact rb 1
  intro i
  exact purple_at_third (source O) cubic w.full w.tait (base O i) (incoming i) (rb i)

/-- The entire ordered word is supplied by one actual field and its marked
face. The three purple values are derived from full cubic properness. -/
theorem single_face_word (cubic : Cubic3 (source O))
    (two : OrbitFacesTwoSided (source O)) (single : w.faces={sector O 5}) :
    jointWord O w.full=L0QuadrilateralEndRepair.squareWord := by
  have outgoing := outgoing_purple O initial baseFace w cubic two single
  have middle (p : Fin 6) : w.full (observedEdge O (.inr p))=
      L0PhysicalCircuitCount.fieldWord w.after p := by
    rw [w.read (.inl (.inr p))]
    exact congrFun w.shape p
  funext p
  fin_cases p
  all_goals first
    | exact outgoing 2
    | exact outgoing 1
    | exact outgoing 0
    | (change w.full (observedEdge O (.inr _))=_; rw [middle]; cases w.after <;> rfl)

end
end Mettapedia.GraphTheory.FourColor.L0SingleFaceEndWord
