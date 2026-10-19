import Mettapedia.GraphTheory.FourColor.PartialPortRouteGeometry

/-! # One physical matching on exposed contacts and retained wires

The exposed part is read from the current exterior's actual Kempe
components. The other part is the edge pairing recovered from the same
partial occurrence. Neither part is chosen by a boundary possibility test.
-/

namespace Mettapedia.GraphTheory.FourColor.PartialPortKempeMatching

open Equiv SimpleGraph SimpleGraphDartRotation
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24RotationCutDartDecomposition GoertzelV24FaceDualConnectedness
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCutParity GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24PortTanglePrimalKempeGraph GoertzelV24VertexSidePrimalKempeTrail
open GoertzelV24CyclicBoundaryClosure
open PartialOpenTangleOccurrence PartialOpenTanglePrimalFrame PartialPortRouteGeometry

noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V W I B : Type} [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  {G : SimpleGraph V} [DecidableRel G.Adj] (data : Data G)
  (P : OpenTangleData W I B) (keep : V → Prop)
  (F : Frame P data.toRotationSystem keep)
  (outer : RetainedDart data.toRotationSystem (Outside keep))

abbrev T := vertexSidePortTangle data (Outside keep) outer

variable (cubic : IsCubic (T data keep outer))
  (c : Coloring (T data keep outer)) (proper : IsProper c) (pair : TaitColorPair)

def exposedMate (p : Exposed F) : Exposed F :=
  (order data P keep F).symm (physicalMate (T data keep outer) cubic c proper pair
    (order data P keep F p))

theorem exposedMate_involutive : Function.Involutive (exposedMate data P keep F outer cubic c proper pair) := by
  intro p
  simp only [exposedMate,Equiv.apply_symm_apply,physicalMate_involutive,Equiv.symm_apply_apply]

def mate (p : B) : B := if h : F.internalReturn p then F.wireMate p
  else (exposedMate data P keep F outer cubic c proper pair ⟨p,h⟩).val

theorem mate_wire (p : B) (h : F.internalReturn p) :
    mate data P keep F outer cubic c proper pair p=F.wireMate p := dif_pos h

theorem mate_external (p : Exposed F) :
    mate data P keep F outer cubic c proper pair p.val=
      (exposedMate data P keep F outer cubic c proper pair p).val := dif_neg p.property

theorem mate_involutive : Function.Involutive (mate data P keep F outer cubic c proper pair) := by
  intro p
  by_cases inside : F.internalReturn p
  · rw [mate_wire data P keep F outer cubic c proper pair p inside,
      mate_wire data P keep F outer cubic c proper pair _ (F.wireMate_internal p inside),
      F.wireMate_involutive]
  · rw [mate_external data P keep F outer cubic c proper pair ⟨p,inside⟩,
      mate_external data P keep F outer cubic c proper pair,
      exposedMate_involutive]

theorem exposed_active (p : Exposed F)
    (ne : exposedMate data P keep F outer cubic c proper pair p≠p) :
    pairActiveDart c pair (.inr (order data P keep F p)) := by
  by_contra inactive
  apply ne
  unfold exposedMate
  rw [physicalMate_eq_self_of_inactive _ cubic c proper pair _ inactive,
    Equiv.symm_apply_apply]

theorem exposed_spec (p : Exposed F)
    (ne : exposedMate data P keep F outer cubic c proper pair p≠p) :
    pairActiveDart c pair (.inr (order data P keep F
      (exposedMate data P keep F outer cubic c proper pair p))) ∧
    KempeConnected (T data keep outer) c pair (.inr (order data P keep F p))
      (.inr (order data P keep F (exposedMate data P keep F outer cubic c proper pair p))) := by
  have equal : physicalMate (T data keep outer) cubic c proper pair (order data P keep F p)=
      order data P keep F (exposedMate data P keep F outer cubic c proper pair p) := by
    simp only [exposedMate,Equiv.apply_symm_apply]
  exact ((physicalMate_eq_iff_of_active _ cubic c proper pair _ _
    (exposed_active data P keep F outer cubic c proper pair p ne)).mp equal).2

def rawPath (p : Exposed F)
    (ne : exposedMate data P keep F outer cubic c proper pair p≠p) :=
  Classical.choose (exists_primalKempePath (T data keep outer) c pair
    (exposed_active data P keep F outer cubic c proper pair p ne)
    (exposed_spec data P keep F outer cubic c proper pair p ne).1
    (exposed_spec data P keep F outer cubic c proper pair p ne).2)

theorem rawPath_path (p : Exposed F)
    (ne : exposedMate data P keep F outer cubic c proper pair p≠p) :
    (rawPath data P keep F outer cubic c proper pair p ne).IsPath :=
  Classical.choose_spec (exists_primalKempePath (T data keep outer) c pair
    (exposed_active data P keep F outer cubic c proper pair p ne)
    (exposed_spec data P keep F outer cubic c proper pair p ne).1
    (exposed_spec data P keep F outer cubic c proper pair p ne).2)

def sidePath (p : Exposed F)
    (ne : exposedMate data P keep F outer cubic c proper pair p≠p) :
    (SideGraph G (Outside keep)).Walk (outsideVertex F p)
      (outsideVertex F (exposedMate data P keep F outer cubic c proper pair p)) :=
  (primalKempeWalkToSide data (Outside keep) outer c pair
    (rawPath data P keep F outer cubic c proper pair p ne)).copy (Subtype.ext rfl) (Subtype.ext rfl)

theorem sidePath_trail (p : Exposed F)
    (ne : exposedMate data P keep F outer cubic c proper pair p≠p) :
    (sidePath data P keep F outer cubic c proper pair p ne).IsTrail := by
  simpa only [sidePath,Walk.isTrail_copy] using
    (primalKempeWalkToSide_isPath data (Outside keep) outer c pair
      (rawPath_path data P keep F outer cubic c proper pair p ne)).isTrail

theorem sidePaths_disjoint (p q : Exposed F)
    (hp : exposedMate data P keep F outer cubic c proper pair p≠p)
    (hq : exposedMate data P keep F outer cubic c proper pair q≠q)
    (qp : q≠p) (qm : q≠exposedMate data P keep F outer cubic c proper pair p) :
    (sidePath data P keep F outer cubic c proper pair q hq).edges.Disjoint
      (sidePath data P keep F outer cubic c proper pair p hp).edges := by
  have different : ¬KempeConnected (T data keep outer) c pair
      (.inr (order data P keep F q)) (.inr (order data P keep F p)) := by
    intro same
    have m : physicalMate (T data keep outer) cubic c proper pair (order data P keep F p)=
        order data P keep F q :=
      (physicalMate_eq_iff_of_active _ cubic c proper pair _ _
        (exposed_active data P keep F outer cubic c proper pair p hp)).mpr
          ⟨(order data P keep F).injective.ne qp,
            exposed_active data P keep F outer cubic c proper pair q hq,same.symm⟩
    apply qm
    unfold exposedMate
    rw [m,Equiv.symm_apply_apply]
  have raw := walk_edges_disjoint_of_not_kempeConnected (T data keep outer) c pair
    (exposed_active data P keep F outer cubic c proper pair q hq)
    (exposed_active data P keep F outer cubic c proper pair p hp) different
    (rawPath data P keep F outer cubic c proper pair q hq)
    (rawPath data P keep F outer cubic c proper pair p hp)
  simpa only [sidePath,Walk.edges_copy] using
    primalKempeWalkToSide_edges_disjoint data (Outside keep) outer c pair _ _ raw

end
end Mettapedia.GraphTheory.FourColor.PartialPortKempeMatching
