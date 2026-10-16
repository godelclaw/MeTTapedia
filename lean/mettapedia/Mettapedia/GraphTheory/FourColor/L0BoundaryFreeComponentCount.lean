import Mettapedia.GraphTheory.FourColor.L0HiddenCircuitParity
import Mettapedia.GraphTheory.FourColor.PortTangleCircuitLocality

/-! # The exact closed-component part of a canonical exterior count

Each of the three colour pairs has exactly two components meeting the
active ports. All remaining components are genuine boundary-free ones.
The identity retains the complete field and counts every hidden loop.
-/

namespace Mettapedia.GraphTheory.FourColor.L0BoundaryFreeComponentCount

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24PortTanglePhysicalKempeClosure GoertzelV24HexagonPairingTargetAwareBoundary
open PortTangleCircuitLocality PortTangleCircuitMultigraph ComponentSupportTransport
open L0PathCircuitCount L0PhysicalCircuitCount L0HiddenCircuitParity
open BoundarySmallCutViability

noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  (T : PortTangle V I (Fin 6)) (c : Coloring T) (after : Bool)
  (shape : word c = fieldWord after)

include shape in
theorem boundary_iff (pair : Fin 3) (v : V) :
    BoundaryAt T c (pairOf pair) v ↔ ∃ p, outsidePort T after pair p = v := by
  constructor
  · rintro ⟨p,active,based⟩
    have observed : pairActiveColor (pairOf pair) (fieldWord after p) := by
      change pairActiveColor (pairOf pair) (word c p) at active
      rwa [shape] at active
    obtain ⟨q,rfl⟩ := active_port_complete after pair p observed
    exact ⟨q,based⟩
  · rintro ⟨p,based⟩
    refine ⟨L0PathCircuitCount.activePort after pair p,?_,based⟩
    change pairActiveColor (pairOf pair) (word c (L0PathCircuitCount.activePort after pair p))
    rw [shape]
    exact active_port after pair p

include shape in
theorem closed_iff_untouched (pair : Fin 3)
    (q : Quotient (componentSetoid (outsideGraph T c pair))) :
    (∀ v, Quotient.mk (componentSetoid (outsideGraph T c pair)) v = q →
      ¬ BoundaryAt T c (pairOf pair) v) ↔
      ¬ StarAttachmentComponents.touched (outsideGraph T c pair) (outsidePort T after pair) q := by
  constructor
  · rintro closed ⟨p,hp⟩
    exact closed (outsidePort T after pair p) hp ((boundary_iff T c after shape pair _).mpr ⟨p,rfl⟩)
  · intro untouched v hv boundary
    obtain ⟨p,based⟩ := (boundary_iff T c after shape pair v).mp boundary
    exact untouched ⟨p,by rw [based]; exact hv⟩

/-- Exactly two exterior components are visible in these actual fields.
The boundary-free part retains every other component. -/
theorem count_with_closed (cubic : GoertzelV24PortTangleCutParity.IsCubic T) (proper : IsProper c)
    (shape : word c = fieldWord after)
    (mates : ∀ pair, physicalMate T cubic c proper pair = fieldMate after pair) (pair : Fin 3) :
    closedCount T c (pairOf pair) + 2 = exteriorCount T c (pairOf pair) := by
  classical
  let H := outsideGraph T c pair
  let ports := outsidePort T after pair
  let Q := Quotient (componentSetoid H)
  have hidden : closedCount T c (pairOf pair) =
      Nat.card {q : Q // ¬ StarAttachmentComponents.touched H ports q} := by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (closed_iff_untouched T c after shape pair)
  have touched := FourPortHiddenCircuitGluing.touched_count H ports (outsideIndex after pair)
    (physical_port_profile T cubic c proper after shape mates pair)
  have partition : Nat.card {q : Q // ¬ StarAttachmentComponents.touched H ports q} +
      Nat.card {q : Q // StarAttachmentComponents.touched H ports q} = Nat.card Q := by
    have partition := Nat.card_congr (Equiv.sumCompl (StarAttachmentComponents.touched H ports))
    simpa only [Nat.card_sum,add_comm] using partition
  rw [hidden]
  change _ + 2 = Nat.card Q
  rw [touched] at partition
  exact partition

end
end Mettapedia.GraphTheory.FourColor.L0BoundaryFreeComponentCount
