import MettapediaFourColor.JunctionFiveRepair
import Mettapedia.GraphTheory.FourColor.KempeChainCertificate

/-!
# Interior exchanges prepare two overlapping junction witnesses

The two witnesses are existing junction fields. One saturated chain in
each field is exchanged. These are actual Kempe components, and all
prescribed boundary values remain fixed. The subsequent overlap theorem
uses both resulting whole fields, rather than their separate port marginals.
-/
namespace FourColor.JunctionOverlapExchange
open TriangularColourFlux JunctionFive
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

abbrev Side := Fin 2

local instance : DecidableRel JunctionFive.graph.Adj := fun v w =>
  inferInstanceAs (Decidable (JunctionFive.adjacent v w))

def state (i : Side) : JunctionStripPatterns.State := if i = 0 then 6 else 5
theorem admitted : ∀ i, JunctionStripPatterns.phase (state i) = portPhase 103 0 := by
  decide +kernel
def palette (i : Side) : Colour → Colour :=
  if i = 0 then ![2,0,1,3] else ![1,0,2,3]

theorem palette_injective : ∀ i, Function.Injective (palette i) := by decide +kernel

def before (i : Side) : JunctionFive.graph.Coloring Colour :=
  .mk (fun v => palette i (JunctionFive.colouring 103 (state i) v)) (by
    intro v w edge same
    exact (JunctionFive.colouring 103 (state i)).valid edge (palette_injective i same))

def chain (i : Side) : List JunctionFive.Vertex :=
  if i = 0 then [53,52,62] else [58,68,80,86]
def root (i : Side) : JunctionFive.Vertex := if i = 0 then 53 else 58

theorem root_mem : ∀ i, root i ∈ chain i := by decide +kernel
theorem chain_connected : ∀ i, (chain i).IsChain JunctionFive.graph.Adj := by
  decide +kernel
theorem chain_active : ∀ i v, v ∈ chain i → before i v = 1 ∨ before i v = 3 := by
  decide +kernel
theorem chain_closed : ∀ i v, v ∈ chain i → ∀ w,
    JunctionFive.graph.Adj v w → (before i w = 1 ∨ before i w = 3) → w ∈ chain i := by
  decide +kernel
theorem boundary_disjoint : ∀ i v,
    required 103 (state i) v ≠ 4 → v ∉ chain i := by decide +kernel

noncomputable def component (i : Side) :
    ((before i).bicoloredSubgraph 1 3).ConnectedComponent :=
  ((before i).bicoloredSubgraph 1 3).connectedComponentMk
    ⟨root i,chain_active i (root i) (root_mem i)⟩

theorem root_in_component (i : Side) :
    root i ∈ (before i).kempeComponentSet 1 3 (component i) :=
  ⟨chain_active i (root i) (root_mem i),rfl⟩

/-- A single physical switch, not an assumed reachability relation. -/
noncomputable def after (i : Side) : JunctionFive.graph.Coloring Colour :=
  (before i).swapOnKempeComponent 1 3 (component i)

def value (i : Side) (v : JunctionFive.Vertex) : Colour :=
  if v ∈ chain i then Equiv.swap 1 3 (before i v) else before i v

theorem after_value (i : Side) (v : JunctionFive.Vertex) : after i v = value i v :=
  (before i).swap_apply_of_chain 1 3 (component i) (chain i)
    (chain_connected i) (chain_active i) (chain_closed i) (root_mem i)
    (root_in_component i) v

theorem physical (i : Side) : Nonempty (Step (before i) (after i)) :=
  ⟨.switch (before i) 1 3 (component i)⟩

theorem boundary_preserved (i : Side) (v : JunctionFive.Vertex)
    (fixed : required 103 (state i) v ≠ 4) : after i v = before i v := by
  rw [after_value,value,ite_eq_right (boundary_disjoint i v fixed)]

theorem boundary_contract (i : Side) (v : JunctionFive.Vertex) (a : Colour)
    (fixed : required 103 (state i) v = a.val) : after i v = palette i a := by
  have bounded := a.isLt
  rw [boundary_preserved i v (by omega)]
  exact congrArg (palette i) (required_value 103 (state i) v a fixed)

end FourColor.JunctionOverlapExchange
