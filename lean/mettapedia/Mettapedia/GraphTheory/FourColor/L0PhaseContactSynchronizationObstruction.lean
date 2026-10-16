import Mettapedia.GraphTheory.FourColor.L0SourceParityReturnObstruction

/-! # Individually reachable contacts need not have a common phase

Two closed cross-pair components occur in the existing initial exterior
and its actual marked red/blue successor. They share a non-purple edge,
but use different incident edges elsewhere. No proper field retaining the
purple edges can make both supports bichromatic at once.

This concerns these two retained supports, not every possible contact
path. It excludes neither alternative contacts nor sequential exchanges
that change the purple edges. The existing literal rim repair is retained.
-/

namespace Mettapedia.GraphTheory.FourColor.L0PhaseContactSynchronizationObstruction

open IncidenceKempeSwitch

set_option autoImplicit false

/-- A shared non-passive edge fixes both proposed colours. At an incident
fork those choices contradict properness. No finiteness is required. -/
theorem shared_edge_fork {V C : Type*} {G : SimpleGraph V}
    (f : G.Coloring C) (passive left right : C) (shared first second : V)
    (adjacent : G.Adj first second)
    (sharedActive : f shared ≠ passive) (firstActive : f first ≠ passive)
    (secondActive : f second ≠ passive)
    (sharedLeft : f shared = left ∨ f shared = passive)
    (sharedRight : f shared = right ∨ f shared = passive)
    (firstLeft : f first = left ∨ f first = passive)
    (secondRight : f second = right ∨ f second = passive) : False := by
  have same : left = right :=
    (sharedLeft.resolve_right sharedActive).symm.trans (sharedRight.resolve_right sharedActive)
  exact f.valid adjacent ((firstLeft.resolve_right firstActive).trans
    (same.trans (secondRight.resolve_right secondActive).symm))

namespace Example

open L0SourceParityReturnObstruction

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

def stage : Fin 2 → Fin 8 := ![0,1]
def other : Fin 2 → Fin 3 := ![1,0]

/-- Two cycles in fields already retained by the source-return example. -/
def contacts : Fin 2 → List Edge :=
  ![[1,0,15,17,40,48,38,4,3,9,35,37,41,13,12,27,20,19,21,23,24,7,6,14,43,34,31,32,54,52,51,49,50,67],
    [1,0,15,17,40,48,47,49,5,4,36,37,41,13,12,27,20,19,21,23,24,7,6,14,43,34,33,9,10,52,53,63,65,67]]

private theorem root_active : ∀ i : Fin 2,
    field (stage i) 1 = other i ∨ field (stage i) 1 = 2 := by decide +kernel

def contact (i : Fin 2) :
    ((field (stage i)).bicoloredSubgraph (other i) 2).ConnectedComponent :=
  ((field (stage i)).bicoloredSubgraph (other i) 2).connectedComponentMk ⟨1,root_active i⟩

private theorem adjacency : ∀ e f, exterior.Adj e f ↔ f ∈ neighbours e := by decide +kernel

private theorem contacts_good : ∀ i : Fin 2,
    (contacts i).IsChain exterior.Adj ∧
    (∀ e ∈ contacts i, field (stage i) e = other i ∨ field (stage i) e = 2) ∧
    (∀ e ∈ contacts i, ∀ f, exterior.Adj e f →
      (field (stage i) f = other i ∨ field (stage i) f = 2) → f ∈ contacts i) ∧
    (1 : Edge) ∈ contacts i := by
  have checked : ∀ i : Fin 2,
      (contacts i).IsChain (fun e f => f ∈ neighbours e) ∧
      (∀ e ∈ contacts i, field (stage i) e = other i ∨ field (stage i) e = 2) ∧
      (∀ e ∈ contacts i, ∀ f, f ∈ neighbours e →
        (field (stage i) f = other i ∨ field (stage i) f = 2) → f ∈ contacts i) ∧
      (1 : Edge) ∈ contacts i := by decide +kernel
  intro i
  obtain ⟨connected,active,closed,based⟩ := checked i
  exact ⟨connected.imp (fun e f h => (adjacency e f).mpr h),active,
    fun e he f adjacent hf => closed e he f ((adjacency e f).mp adjacent) hf,based⟩

/-- The lists describe whole current components, including maximality. -/
theorem contact_membership (i : Fin 2) (e : Edge) :
    e ∈ (field (stage i)).kempeComponentSet (other i) 2 (contact i) ↔ e ∈ contacts i :=
  (field (stage i)).kempe_component_iff_mem_chain (other i) 2 (contact i)
    (contacts i) (contacts_good i).1 (contacts_good i).2.1
    (contacts_good i).2.2.1 (contacts_good i).2.2.2
    ((field (stage i)).mem_kempeComponentSet_self (root_active i)) e

theorem contact_closed (i : Fin 2) (p : Fin 6) :
    port p ∉ (field (stage i)).kempeComponentSet (other i) 2 (contact i) := by
  rw [contact_membership]
  revert i p
  decide +kernel

/-- A necessary condition for a support to be a red/purple or blue/purple
component in a proposed common field. -/
def BichromaticSupport (f : Field) (i : Fin 2) : Prop :=
  ∃ a : Fin 3, a ≠ 2 ∧ ∀ e ∈ contacts i, f e = a ∨ f e = 2

theorem actual_bichromatic (i : Fin 2) : BichromaticSupport (field (stage i)) i := by
  refine ⟨other i,?_,(contacts_good i).2.1⟩
  revert i
  decide +kernel

/-- The very small fork certificate excludes every proper common field
with the same purple edges, and therefore every red/blue phase. -/
theorem no_common_field (f : Field)
    (purple : ∀ e, f e = 2 ↔ field 0 e = 2) :
    ¬ (BichromaticSupport f 0 ∧ BichromaticSupport f 1) := by
  rintro ⟨⟨a,_,first⟩,⟨b,_,second⟩⟩
  have atShared : f 1 ≠ 2 := fun h =>
    (by decide +kernel : field 0 1 ≠ 2) ((purple 1).mp h)
  have atFirst : f 3 ≠ 2 := fun h =>
    (by decide +kernel : field 0 3 ≠ 2) ((purple 3).mp h)
  have atSecond : f 5 ≠ 2 := fun h =>
    (by decide +kernel : field 0 5 ≠ 2) ((purple 5).mp h)
  exact shared_edge_fork f 2 a b 1 3 5 (by decide +kernel)
    atShared atFirst atSecond
    (first 1 (by decide +kernel)) (second 1 (by decide +kernel))
    (first 3 (by decide +kernel)) (second 5 (by decide +kernel))

/-- Both contacts are genuinely available from the same initial field;
the second is read after the recorded maximal-component switch. -/
theorem individually_reachable :
    exterior.KempeStep (field 0) (field 1) ∧
    BichromaticSupport (field 0) 0 ∧ BichromaticSupport (field 1) 1 ∧
    (∀ e, field 1 e = 2 ↔ field 0 e = 2) := by
  refine ⟨(avoiding_step 0).1,actual_bichromatic 0,actual_bichromatic 1,?_⟩
  decide +kernel

/-- The obstruction to a common phase does not obstruct the existing
sequential history or its literal larger-rim reconstruction. -/
theorem separate_repair_retained :
    Relation.ReflTransGen exterior.KempeStep (field 0) (repairField 2) ∧
    Nonempty (GoertzelV24PortTangleGluing.PortTangle.Col FullereneL0ColourContract.expanded
      (taitWord (repairField 2))) :=
  ⟨separate_repair_history,separate_literal_reconstruction⟩

end
end Example
end Mettapedia.GraphTheory.FourColor.L0PhaseContactSynchronizationObstruction
