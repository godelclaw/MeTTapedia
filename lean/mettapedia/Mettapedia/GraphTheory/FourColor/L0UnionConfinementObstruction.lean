import Mettapedia.GraphTheory.FourColor.L0SourceParityReturnObstruction
import Mettapedia.GraphTheory.Kempe.AnchoredChains
import Mettapedia.GraphTheory.Kempe.Symm

/-! # A local exchange can draw the marked component outside both shores

The incidence and original complete field are the preserved native source.
After its marked red/blue switch, a closed blue/purple component lies in
the union of the marked shore and its own shore. The subsequent switch is
unchanged outside that union, yet the new red/blue component at the same
root leaves it along a five-edge active path.

Actual source and exterior component switches, shared complete readings,
the protected ports and the escaped edge are kernel checked. Native
rotation, the two facial shores and their union are independently replayed
in `check_l0_union_confinement.py`. No new graph or initial colouring data
are added.
This rejects confinement in the union; it does not reject every useful
exchange, whole-class minimality or unrestricted L0 repair.
-/

namespace Mettapedia.GraphTheory.FourColor.L0UnionConfinementObstruction

open _root_.SimpleGraph L0SourceParityReturnObstruction

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

instance : DecidableRel sewn.Adj := IncidenceKempeSwitch.graphDecidableRel _ _
instance : DecidableRel exterior.Adj := IncidenceKempeSwitch.graphDecidableRel _ _

abbrev original := sourceField 0
def markedTrace : List SourceEdge := sourceChains0 0 ⟨0,by decide⟩

private theorem marked_good : markedTrace.IsChain sewn.Adj ∧
    (∀ e ∈ markedTrace, original e = 0 ∨ original e = 1) ∧
    (∀ e ∈ markedTrace, ∀ f, sewn.Adj e f →
      original f = 0 ∨ original f = 1 → f ∈ markedTrace) ∧
    (78 : SourceEdge) ∈ markedTrace := by decide +kernel

def originalMarked : (original.bicoloredSubgraph 0 1).ConnectedComponent :=
  (original.bicoloredSubgraph 0 1).connectedComponentMk
    ⟨78,marked_good.2.1 78 marked_good.2.2.2⟩

theorem original_marked_iff (e : SourceEdge) :
    e ∈ original.kempeComponentSet 0 1 originalMarked ↔ e ∈ markedTrace :=
  original.kempe_component_iff_mem_chain 0 1 originalMarked markedTrace
    marked_good.1 marked_good.2.1 marked_good.2.2.1 marked_good.2.2.2
    (original.mem_kempeComponentSet_self (marked_good.2.1 78 marked_good.2.2.2)) e

def before := original.swapOnKempeComponent 0 1 originalMarked
def beforeValue (e : SourceEdge) : Fin 3 :=
  if e ∈ markedTrace then Equiv.swap 0 1 (original e) else original e

theorem before_apply (e : SourceEdge) : before e = beforeValue e := by
  classical
  change (if e ∈ original.kempeComponentSet 0 1 originalMarked then _ else _) = _
  simp only [original_marked_iff,beforeValue]

def marked : (before.bicoloredSubgraph 0 1).ConnectedComponent :=
  (before.bicoloredSubgraph 0 1).connectedComponentMk
    ⟨78,by change before 78 = 0 ∨ before 78 = 1; rw [before_apply]; decide +kernel⟩

theorem marked_iff (e : SourceEdge) :
    e ∈ before.kempeComponentSet 0 1 marked ↔ e ∈ markedTrace := by
  have same := original.kempeComponentSet_mk_eq_of_bicoloredSet_eq before
    (original.bicoloredSet_swapOnKempeComponent 0 1 originalMarked).symm
    (marked_good.2.1 78 marked_good.2.2.2)
    (show before 78 = 0 ∨ before 78 = 1 from by rw [before_apply]; decide +kernel)
  exact (show e ∈ before.kempeComponentSet 0 1 marked ↔
      e ∈ original.kempeComponentSet 0 1 originalMarked from Set.ext_iff.mp same e).trans
    (original_marked_iff e)

def exchangeTrace : List SourceEdge := [3,4,38,48,68,67,50,49,51,52,54,32,31,34,42,13,11,14,44,29,30,56,58,46,8,7,26,27,16,17,39,37,35,9]
def unionEdges : Finset SourceEdge := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,29,30,31,32,33,34,35,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,54,56,58,59,60,61,62,67,68,70,78,83}

private theorem exchange_good : exchangeTrace.IsChain sewn.Adj ∧
    (∀ e ∈ exchangeTrace, before e = 1 ∨ before e = 2) ∧
    (∀ e ∈ exchangeTrace, ∀ f, sewn.Adj e f →
      before f = 1 ∨ before f = 2 → f ∈ exchangeTrace) ∧
    (3 : SourceEdge) ∈ exchangeTrace := by
  simp only [before_apply]
  decide +kernel

def exchange : (before.bicoloredSubgraph 1 2).ConnectedComponent :=
  (before.bicoloredSubgraph 1 2).connectedComponentMk
    ⟨3,exchange_good.2.1 3 exchange_good.2.2.2⟩

theorem exchange_iff (e : SourceEdge) :
    e ∈ before.kempeComponentSet 1 2 exchange ↔ e ∈ exchangeTrace :=
  before.kempe_component_iff_mem_chain 1 2 exchange exchangeTrace
    exchange_good.1 exchange_good.2.1 exchange_good.2.2.1 exchange_good.2.2.2
    (before.mem_kempeComponentSet_self (exchange_good.2.1 3 exchange_good.2.2.2)) e

def after := before.swapOnKempeComponent 1 2 exchange
def afterValue (e : SourceEdge) : Fin 3 :=
  if e ∈ exchangeTrace then Equiv.swap 1 2 (beforeValue e) else beforeValue e

theorem after_apply (e : SourceEdge) : after e = afterValue e := by
  classical
  change (if e ∈ before.kempeComponentSet 1 2 exchange then _ else _) = _
  simp only [exchange_iff,before_apply,afterValue]

theorem marked_inside_union : before.kempeComponentSet 0 1 marked ⊆ unionEdges := by
  intro e he
  exact (by decide +kernel : ∀ e ∈ markedTrace, e ∈ unionEdges) e ((marked_iff e).mp he)

theorem exchange_inside_union : before.kempeComponentSet 1 2 exchange ⊆ unionEdges := by
  intro e he
  exact (by decide +kernel : ∀ e ∈ exchangeTrace, e ∈ unionEdges) e ((exchange_iff e).mp he)

theorem unchanged_outside_union (e : SourceEdge) (outside : e ∉ unionEdges) :
    after e = before e :=
  before.swapOnKempeComponent_apply_of_not_mem (fun h => outside (exchange_inside_union h))

def escapeTrace : List SourceEdge := [78,62,59,56,57]

private theorem escape_connected : escapeTrace.IsChain sewn.Adj := by decide +kernel
private theorem escape_active : ∀ e ∈ escapeTrace, after e = 0 ∨ after e = 1 := by
  simp only [after_apply]
  decide +kernel

def afterMarked : (after.bicoloredSubgraph 0 1).ConnectedComponent :=
  (after.bicoloredSubgraph 0 1).connectedComponentMk
    ⟨78,escape_active 78 (by decide)⟩

/-- The root is unchanged, but its current whole component leaves the
support containing both original components. No history enumeration is used. -/
theorem escapes_union : ∃ e : SourceEdge,
    e ∈ after.kempeComponentSet 0 1 afterMarked ∧ e ∉ unionEdges := by
  refine ⟨57,?_,by decide +kernel⟩
  exact after.mem_component_along_chain 0 1 afterMarked escapeTrace
    escape_connected escape_active (by decide) (by decide)
    (after.mem_kempeComponentSet_self (escape_active 78 (by decide)))

theorem root_unchanged : after 78 = before 78 := by
  rw [after_apply,before_apply]
  decide +kernel

theorem before_reads_exterior : ∀ e : Edge, before (e.castLE (by decide)) = field 1 e := by
  simp only [before_apply]
  decide +kernel

def exteriorTrace : List Edge := exchangeTrace.map
  (fun e => ⟨e.val % 84,Nat.mod_lt _ (by decide)⟩)

private theorem exterior_good : exteriorTrace.IsChain exterior.Adj ∧
    (∀ e ∈ exteriorTrace, field 1 e = 1 ∨ field 1 e = 2) ∧
    (∀ e ∈ exteriorTrace, ∀ f, exterior.Adj e f →
      field 1 f = 1 ∨ field 1 f = 2 → f ∈ exteriorTrace) ∧
    (3 : Edge) ∈ exteriorTrace := by decide +kernel

def exteriorComponent : ((field 1).bicoloredSubgraph 1 2).ConnectedComponent :=
  ((field 1).bicoloredSubgraph 1 2).connectedComponentMk
    ⟨3,exterior_good.2.1 3 exterior_good.2.2.2⟩

def afterExterior := (field 1).swapOnKempeComponent 1 2 exteriorComponent

theorem after_reads_exterior (e : Edge) :
    after (e.castLE (by decide)) = afterExterior e := by
  dsimp only [afterExterior]
  rw [after_apply]
  rw [(field 1).swap_apply_of_chain 1 2 exteriorComponent exteriorTrace
    exterior_good.1 exterior_good.2.1 exterior_good.2.2.1 exterior_good.2.2.2
    ((field 1).mem_kempeComponentSet_self (exterior_good.2.1 3 exterior_good.2.2.2))]
  have membership : ∀ e : Edge, e.castLE (by decide) ∈ exchangeTrace ↔ e ∈ exteriorTrace := by
    decide +kernel
  simp only [afterValue,← before_apply,before_reads_exterior,membership]

theorem actual_exterior_step : exterior.KempeStep (field 1) afterExterior :=
  ⟨1,2,exteriorComponent,rfl⟩

theorem ports_unchanged (p : Fin 6) : afterExterior (port p) = field 1 (port p) := by
  rw [← after_reads_exterior,← before_reads_exterior,after_apply,before_apply]
  revert p
  decide +kernel

end
end Mettapedia.GraphTheory.FourColor.L0UnionConfinementObstruction
