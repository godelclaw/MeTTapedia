import Mettapedia.GraphTheory.FourColor.OpenTangleDartRecognition
import Mettapedia.GraphTheory.FourColor.PortTangleKempeIsomorphism
import Mettapedia.GraphTheory.FourColor.GoertzelV24RotationSystemPrimalGraphBacking

/-! # Exact vertex shores under canonical graph backing

The same vertex side and all of its darts transport to the canonical
simple-graph backing. Internal reversals, boundary ports and rotations
are retained together. Both shores can use this change of representation.
-/

namespace Mettapedia.GraphTheory.FourColor.OpenTanglePrimalShore

open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24RotationCutDartDecomposition
open GoertzelV24RotationSystemPrimalGraphBacking GoertzelV24FaceDualConnectedness
open OpenTangleIsomorphism
open GoertzelV24PortTangleGluing

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (RS : RotationSystem V E) (simple : Function.Injective RS.endpoints) (keep : V → Prop)

local instance adj : DecidableRel (rotationPrimalGraph RS).Adj := Classical.decRel _

abbrev backed := (graphData RS simple).toRotationSystem

def retained : RetainedDart RS keep ≃ RetainedDart (backed RS simple) keep :=
  (primalDartEquiv RS simple).subtypeEquiv (fun d => by
    change keep (RS.vertOf d) ↔ keep ((primalDartEquiv RS simple d).fst)
    rw [primalDartEquiv_fst])

variable (outer : RetainedDart RS keep)

abbrev origin := ofVertexSide RS keep outer
abbrev destination := ofVertexSide (backed RS simple) keep (retained RS simple keep outer)

def darts : InternalDart RS keep ⊕ BoundaryDart RS keep ≃
    RetainedDart (backed RS simple) keep :=
  (retainedDartEquivInternalSumBoundary RS keep).symm.trans (retained RS simple keep)

private theorem internal_kept (i : InternalDart RS keep) :
    keep ((backed RS simple).vertOf ((backed RS simple).alpha
      (darts RS simple keep (.inl i)).val)) := by
  change keep ((primalDartEquiv RS simple i.val.val).symm.fst)
  rw [← primalDartEquiv_alpha,primalDartEquiv_fst]
  exact i.property

private theorem boundary_leaves (p : BoundaryDart RS keep) :
    ¬keep ((backed RS simple).vertOf ((backed RS simple).alpha
      (darts RS simple keep (.inr p)).val)) := by
  change ¬keep ((primalDartEquiv RS simple p.val.val).symm.fst)
  rw [← primalDartEquiv_alpha,primalDartEquiv_fst]
  exact p.property

def iso : Iso (origin RS keep outer) (destination RS simple keep outer) := by
  apply ofRetainedDarts (origin RS keep outer) (backed RS simple) keep
    (retained RS simple keep outer) (Equiv.refl _) (darts RS simple keep)
    (internal_kept RS simple keep) (boundary_leaves RS simple keep)
  · intro i
    exact primalDartEquiv_alpha RS simple i.val.val
  · intro d
    apply Subtype.ext
    cases d <;> rfl
  · intro d
    apply Subtype.ext
    change primalDartEquiv RS simple
      (((retainedDartEquivInternalSumBoundary RS keep).symm
        ((origin RS keep outer).rho d)).val)=_
    rw [ofVertexSide_rho_underlying]
    exact primalDartEquiv_rho RS simple _

theorem boundary (p : BoundaryDart RS keep) :
    ((iso RS simple keep outer).boundary p).val.val=primalDartEquiv RS simple p.val.val := rfl

end

section Composition
variable {V I B W J C X K D : Type}
  {P : OpenTangleData V I B} {Q : OpenTangleData W J C} {R : OpenTangleData X K D}

def compose (e : Iso P Q) (f : Iso Q R) : Iso P R where
  vertex := e.vertex.trans f.vertex
  interior := e.interior.trans f.interior
  boundary := e.boundary.trans f.boundary
  alpha i := (congrArg f.interior (e.alpha i)).trans (f.alpha _)
  vert d := by
    change f.vertex (e.vertex (P.vertOf d))=R.vertOf _
    rw [e.vert,f.vert]
    cases d <;> rfl
  rotation d := by
    have comp (x : I ⊕ B) :
        Equiv.sumCongr (e.interior.trans f.interior) (e.boundary.trans f.boundary) x=
          f.darts (e.darts x) := by cases x <;> rfl
    rw [comp,comp]
    exact (congrArg f.darts (e.rotation d)).trans (f.rotation (e.darts d))

def portIso (e : Iso P Q) : PortTangleKempeIsomorphism.Iso
    (ofOpenTangleData P) (ofOpenTangleData Q) where
  vertex := e.vertex
  interior := e.interior
  boundary := e.boundary
  alpha := e.alpha
  vert := e.vert

end Composition
end Mettapedia.GraphTheory.FourColor.OpenTanglePrimalShore
