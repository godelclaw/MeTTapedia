import Mettapedia.GraphTheory.FourColor.L0CanonicalExchangeLocks
import Mettapedia.GraphTheory.FourColor.L0PathCircuitCount
import Mettapedia.GraphTheory.FourColor.PortTangleCircuitMultigraph

/-! # Source circuit counts from actual exterior matchings

The four active ports are read from one proper exterior colouring.
Its actual physical mates give the exterior path pairing; no choice of
matching is supplied independently. Visibility explicitly excludes closed
exterior components in this counting branch.
-/

namespace Mettapedia.GraphTheory.FourColor.L0PhysicalCircuitCount

open Color FullereneL0ColourContract L0CanonicalObstruction L0CanonicalExchangeLocks
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24PortTanglePhysicalKempeClosure GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24BoundaryEssentialGluing GoertzelV24BoundaryEssentialGluing.Multigraph
open BoundarySmallCutViability L0PathCircuitCount

noncomputable section

def pairOf : Fin 3 → TaitColorPair := ![.redBlue,.redPurple,.bluePurple]
def fieldWord (after : Bool) : Word := if after then exchangeWord false else exteriorWord false
def fieldMate (after : Bool) (pair : TaitColorPair) : Fin 6 → Fin 6 :=
  if after then exchangeMate false pair else boundaryMate false pair

theorem active_port : ∀ after pair p,
    pairActiveColor (pairOf pair) (fieldWord after (activePort after pair p)) := by
  unfold pairActiveColor Color.twoColor
  decide +kernel

theorem active_port_complete : ∀ after pair p,
    pairActiveColor (pairOf pair) (fieldWord after p) → ∃ q, activePort after pair q = p := by
  unfold pairActiveColor Color.twoColor
  decide +kernel

theorem active_port_injective : ∀ after pair, Function.Injective (L0PathCircuitCount.activePort after pair) := by
  decide +kernel

theorem active_mate : ∀ after pair p,
    fieldMate after (pairOf pair) (activePort after pair p) =
      activePort after pair (FourPortCircuitGluing.mate (outsideIndex after pair) p) := by
  decide +kernel

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  (T : PortTangle V I (Fin 6)) (cubic : IsCubic T)
  (c : Coloring T) (proper : IsProper c) (after : Bool)
  (shape : word c = fieldWord after)
  (mates : ∀ pair, physicalMate T cubic c proper pair = fieldMate after pair)

def outsideGraph (pair : Fin 3) := PortTangleCircuitMultigraph.circuit T c (pairOf pair)
def outsidePort (pair : Fin 3) (p : Fin 4) := T.vert (.inr (activePort after pair p))
def sourceGraph (pair : Fin 3) :=
  glue (outsideGraph T c pair) (pathPair pair)
    (outsidePort T after pair) (pathPort after pair)

include shape mates in
theorem physical_port_profile (pair : Fin 3) (p q : Fin 4) :
    (outsideGraph T c pair).Reach (outsidePort T after pair p) (outsidePort T after pair q) ↔
      q = p ∨ q = FourPortCircuitGluing.mate (outsideIndex after pair) p := by
  have active (r : Fin 4) : pairActiveDart c (pairOf pair) (.inr (activePort after pair r)) := by
    change pairActiveColor (pairOf pair) (word c (activePort after pair r))
    rw [shape]
    exact active_port after pair r
  unfold outsideGraph outsidePort
  rw [PortTangleCircuitMultigraph.port_reach_iff T c (pairOf pair) cubic proper _ _
    (active p) (active q),mates,active_mate]
  exact or_congr (active_port_injective after pair).eq_iff (active_port_injective after pair).eq_iff

include cubic proper shape in
theorem physical_visible (pair : Fin 3)
    (visible : PortTangleCircuitMultigraph.AllMeetBoundary T c (pairOf pair)) (v : V) :
    ∃ p, (outsideGraph T c pair).Reach v (outsidePort T after pair p) := by
  obtain ⟨p,active,path⟩ := PortTangleCircuitMultigraph.visible_of_allMeetBoundary
    T c (pairOf pair) cubic proper visible v
  have hp : pairActiveColor (pairOf pair) (fieldWord after p) := by
    change pairActiveColor (pairOf pair) (word c p) at active
    rwa [shape] at active
  obtain ⟨q,rfl⟩ := active_port_complete after pair p hp
  exact ⟨q,path⟩

include shape mates in
/-- A whole-field statement, uniform in the exterior's size. -/
theorem source_count (pair : Fin 3)
    (visible : PortTangleCircuitMultigraph.AllMeetBoundary T c (pairOf pair)) :
    Nat.card (Quotient (componentSetoid (sourceGraph T c after pair))) =
      expectedCount after pair :=
  source_component_count (outsideGraph T c pair) (outsidePort T after pair) after pair
    (physical_visible T cubic c proper after shape pair visible)
    (physical_port_profile T cubic c proper after shape mates pair)

include shape mates in
theorem three_pair_count
    (visible : ∀ pair, PortTangleCircuitMultigraph.AllMeetBoundary T c (pairOf pair)) :
    ∑ pair : Fin 3, Nat.card (Quotient (componentSetoid (sourceGraph T c after pair))) =
      if after then 6 else 5 :=
  three_pair_sum (outsideGraph T c) (outsidePort T after) after
    (fun pair => physical_visible T cubic c proper after shape pair (visible pair))
    (physical_port_profile T cubic c proper after shape mates)

end
end Mettapedia.GraphTheory.FourColor.L0PhysicalCircuitCount
