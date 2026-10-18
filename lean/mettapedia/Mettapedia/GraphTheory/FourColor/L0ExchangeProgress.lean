import Mettapedia.GraphTheory.FourColor.L0EndPortRigidity
import Mettapedia.GraphTheory.FourColor.L0UnionConfinementObstruction

/-! # Finishing after an exchange unlocks the actual boundary pairing

An observed mismatch from the canonical mate gives a single physical switch
into Ready. It composes with the preparation and literal rim reconstruction.
This does not assert that every escaping exchange unlocks the boundary.

The saved exchange that escapes the union of its original supports has a
successful continuation here. Its growing marked side does not obstruct
repair: a further whole red/blue component reconstructs the larger rim.
-/

namespace Mettapedia.GraphTheory.FourColor.L0ExchangeProgress

open GoertzelV24OpenTangleComposition GoertzelV24PortTangleGluing
open GoertzelV24PortTangleGluing.PortTangle GoertzelV24PortTangleCutParity
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24PortTanglePhysicalKempeClosure GoertzelV24PhysicalKempeNoncrossingClosure
open L0PhysicalCircuitCount L0CanonicalObstruction L0CanonicalExchangeLocks
open L0RimCoclosure PortTangleKempeHistory FullereneL0ColourContract
open GoertzelV24ForkInterfaceSupport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  (T : PortTangle V I (Fin 6))

/-- Both canonical fields use the same one-switch test on their actual mate. -/
theorem mate_mismatch_ready (cubic : GoertzelV24PortTangleCutParity.IsCubic T)
    (c : Coloring T) (proper : IsProper c)
    (after : Bool) (shape : word c = fieldWord after) (pair : TaitColorPair)
    (noncrossing : IsNoncrossingMatching (physicalMate T cubic c proper pair))
    (mismatch : physicalMate T cubic c proper pair ≠ fieldMate after pair) :
    ∃ p, Ready (word (boundarySwitch T c pair
      {p,physicalMate T cubic c proper pair p})) := by
  cases after with
  | false => exact physical_mate_mismatch_ready T cubic c proper false shape pair noncrossing mismatch
  | true => exact exchange_mate_mismatch_ready T cubic c proper false shape pair noncrossing mismatch

/-- Preparatory exchanges may enlarge a marked side. A wrong actual mate
still supplies a finite finishing history and a compatible literal rim. -/
theorem unlocked_repair (cubic : GoertzelV24PortTangleCutParity.IsCubic T)
    (initial c : Coloring T)
    (proper : IsProper initial) (preparation : History T initial c)
    (after : Bool) (shape : word c = fieldWord after) (pair : TaitColorPair)
    (noncrossing : ∀ (d : Coloring T) (hd : IsProper d) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) T cubic d hd pair))
    (mismatch : physicalMate T cubic c (preparation.isProper T proper) pair ≠
      fieldMate after pair) :
    ∃ d : Coloring T, History T initial d ∧ IsProper d ∧
      Nonempty (Col expanded (word d)) := by
  have cp := preparation.isProper T proper
  obtain ⟨p,ready⟩ := mate_mismatch_ready T cubic c cp after shape pair
    (noncrossing c cp pair) mismatch
  exact prefix_ready_repair T (Equiv.refl _) cubic initial _ proper
    (preparation.trans T (boundarySwitch_history T c pair
      {p,physicalMate T cubic c cp pair p})) ready noncrossing

omit T in
/-- An actual canonical witness provides the common reached field consumed
by the finishing law. No minimum or exchange-supply assertion is assumed. -/
theorem witness_unlocked_repair (O : OpenTangleData V I (Fin 6))
    (sphere : GoertzelV24TwoEdgeCutMinimality.BridgelessSphericalCubicMapData
      (L0SewnCircuitCount.source O))
    (initial : Coloring (L0SewnCircuitCount.outside O)) (proper : IsProper initial)
    (base : GoertzelV24FaceOrbitIncidence.OrbitFace (L0SewnCircuitCount.source O))
    (w : L0MinimumMarkedRegion.Witness O initial base) (pair : TaitColorPair)
    (noncrossing : ∀ (d : Coloring (L0SewnCircuitCount.outside O)) (hd : IsProper d) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _)
        (L0SewnCircuitCount.outside O) (L0AffectedClosedComponent.exteriorCubic O sphere) d hd pair))
    (mismatch : physicalMate (L0SewnCircuitCount.outside O)
      (L0AffectedClosedComponent.exteriorCubic O sphere) w.field w.proper pair ≠
      fieldMate w.after pair) :
    ∃ d, History (L0SewnCircuitCount.outside O) initial d ∧ IsProper d ∧
      Nonempty (Col expanded (word d)) :=
  unlocked_repair (L0SewnCircuitCount.outside O)
    (L0AffectedClosedComponent.exteriorCubic O sphere) initial w.field proper
    w.reached w.after w.shape pair noncrossing mismatch

namespace GrowingExample

open L0SourceParityReturnObstruction L0UnionConfinementObstruction

local instance : DecidableRel exterior.Adj := IncidenceKempeSwitch.graphDecidableRel _ _

/-- The final component is read in the complete field after the escaping
exchange, rather than selected from the old field's component partition. -/
def continuation : List Edge := [82,73,71,66,65,67,1,2,70,22,21,83]

private theorem continuation_good : continuation.IsChain exterior.Adj ∧
    (∀ e ∈ continuation, afterExterior e = 0 ∨ afterExterior e = 1) ∧
    (∀ e ∈ continuation, ∀ f, exterior.Adj e f →
      afterExterior f = 0 ∨ afterExterior f = 1 → f ∈ continuation) ∧
    (82 : Edge) ∈ continuation := by
  simp only [← after_reads_exterior,after_apply]
  decide +kernel

def component : (afterExterior.bicoloredSubgraph 0 1).ConnectedComponent :=
  (afterExterior.bicoloredSubgraph 0 1).connectedComponentMk
    ⟨82,continuation_good.2.1 82 continuation_good.2.2.2⟩

theorem component_membership (e : Edge) :
    e ∈ afterExterior.kempeComponentSet 0 1 component ↔ e ∈ continuation :=
  afterExterior.kempe_component_iff_mem_chain 0 1 component continuation
    continuation_good.1 continuation_good.2.1 continuation_good.2.2.1
    continuation_good.2.2.2
    (afterExterior.mem_kempeComponentSet_self
      (continuation_good.2.1 82 continuation_good.2.2.2)) e

/-- The current component pairs ports four and five. It therefore changes
a middle port, as required by the uniform end-port obstruction. -/
theorem component_ports (p : Fin 6) :
    port p ∈ afterExterior.kempeComponentSet 0 1 component ↔ p = 4 ∨ p = 5 := by
  rw [component_membership]
  revert p
  decide +kernel

def repaired : Field := afterExterior.swapOnKempeComponent 0 1 component

theorem repaired_apply (e : Edge) : repaired e =
    if e ∈ continuation then Equiv.swap 0 1 (afterExterior e) else afterExterior e :=
  afterExterior.swap_apply_of_chain 0 1 component continuation
    continuation_good.1 continuation_good.2.1 continuation_good.2.2.1
    continuation_good.2.2.2
    (afterExterior.mem_kempeComponentSet_self
      (continuation_good.2.1 82 continuation_good.2.2.2)) e

theorem actual_finishing_step : exterior.KempeStep afterExterior repaired :=
  ⟨0,1,component,rfl⟩

/-- The prefix, escaping exchange and finishing switch share all their
actual intermediate colourings. -/
theorem repair_history : Relation.ReflTransGen exterior.KempeStep (field 0) repaired := by
  have first : exterior.KempeStep (field 0) (field 1) :=
    ⟨(pairs 0).1,(pairs 0).2,L0SourceParityReturnObstruction.component 0,actual_step 0⟩
  exact ((Relation.ReflTransGen.single first).tail actual_exterior_step).tail actual_finishing_step

theorem rim_extension : NewExtension (taitWord repaired)
    ![purple,red,blue,red,purple,red,purple,blue,blue] := by
  unfold NewExtension
  simp only [taitWord,repaired_apply,← after_reads_exterior,after_apply]
  decide +kernel

theorem literal_reconstruction : Nonempty (Col expanded (taitWord repaired)) :=
  literal_rim rim_extension

end GrowingExample
end
end Mettapedia.GraphTheory.FourColor.L0ExchangeProgress
