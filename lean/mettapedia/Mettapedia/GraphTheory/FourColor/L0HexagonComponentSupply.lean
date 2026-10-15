import Mettapedia.GraphTheory.FourColor.SixPortComponentExchange
import Mettapedia.GraphTheory.FourColor.L0HexagonExchangeExample

/-! # Actual exterior supply for the hexagon component exchange

The preserved native example supplies the entire exterior graph, its six
ordered hexagon vertices, and the exact joint connection relation. Adding
the old or new alternating hexagon edges recovers the actual two-colour
graphs, closed through the removed four-vertex path.

The closure is geometric and uncoloured. All other current two-colour
components remain present. The finite checks concern one existing graph
and three paths, not a table of colourings or a universal supply claim.
-/

namespace Mettapedia.GraphTheory.FourColor.L0HexagonComponentSupply

open L0DefectMonotoneTrap L0HexagonExchangeExample
open HexagonExcursionExchange SixPortComponentExchange

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

abbrev Ambient := Fin 40

/-- The retained vertices keep their existing labels. The four deleted
vertices have labels 36--39 in their actual path order. -/
def edgeEnds (e : Edge) : Ambient × Ambient :=
  if h : e.val < 51 then
    let pair := ends ⟨e.val,h⟩
    (⟨pair.1.val,by omega⟩,⟨pair.2.val,by omega⟩)
  else
    let p : Fin 6 := ⟨e.val-51,by omega⟩
    (![36,38,39,39,37,36] p,![10,4,22,20,21,11] p)

def closingEdges : List (Ambient × Ambient) := [(36,37),(37,38),(38,39)]

def edgeGraph (edges : List (Ambient × Ambient)) : SimpleGraph Ambient where
  Adj x y := x ≠ y ∧ ((x,y) ∈ edges ∨ (y,x) ∈ edges)
  symm := ⟨by intro x y h; exact ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨by intro x h; exact h.1 rfl⟩

instance (edges : List (Ambient × Ambient)) : DecidableRel (edgeGraph edges).Adj := by
  dsimp [edgeGraph]
  infer_instance

/-- All current red/blue edges, including components not marked for repair,
and the actual uncoloured closing path. -/
def closedField (C : Field) : SimpleGraph Ambient :=
  edgeGraph (((List.finRange 57).filter fun e => C e = 0 ∨ C e = 1).map edgeEnds ++
    closingEdges)

def outside : SimpleGraph Ambient :=
  edgeGraph (((List.finRange 57).filter fun e =>
    (initial e = 0 ∨ initial e = 1) ∧ e ∉ afterHexChain).map edgeEnds ++ closingEdges)

instance (C : Field) : DecidableRel (closedField C).Adj := by
  dsimp [closedField]
  infer_instance

instance : DecidableRel outside.Adj := by
  dsimp [outside]
  infer_instance

def port : Fin 6 → Ambient := ![23,24,25,32,31,27]

def firstStrand : List Ambient := [23,5,9,10,3,27]
def closingStrand : List Ambient := [24,15,6,7,8,11,36,37,38,39,20,21,0,12,13,17,16,26,25]
def thirdStrand : List Ambient := [32,33,34,35,14,1,19,18,28,29,30,31]

/-- The other open two-colour component attaches to the closing strand
through vertices 38 and 39. It is retained, rather than silently discarded. -/
def region (v : Ambient) : Fin 3 :=
  if v ∈ firstStrand then 0 else if v ∈ thirdStrand then 2 else 1

private theorem region_preserved : ∀ x y, outside.Adj x y → region x = region y := by
  decide +kernel

private theorem region_of_reachable {x y : Ambient} (h : outside.Reachable x y) :
    region x = region y := by
  obtain ⟨walk⟩ := h
  induction walk with
  | nil => rfl
  | cons edge _ ih => exact (region_preserved _ _ edge).trans ih

private theorem paired_strands (p : Fin 6) :
    outside.Reachable (port p) (port (after p)) := by
  have first : outside.Reachable 23 27 :=
    (SimpleGraph.Walk.ofSupport firstStrand (by decide +kernel) (by decide +kernel)).reachable
  have closing : outside.Reachable 24 25 :=
    (SimpleGraph.Walk.ofSupport closingStrand (by decide +kernel) (by decide +kernel)).reachable
  have third : outside.Reachable 32 31 :=
    (SimpleGraph.Walk.ofSupport thirdStrand (by decide +kernel) (by decide +kernel)).reachable
  fin_cases p
  · exact first
  · exact closing
  · exact closing.symm
  · exact third
  · exact third.symm
  · exact first.symm

/-- Exact connectivity of the supplied whole exterior. Its paths and
separating labels are checked independently of the generic exchange law. -/
theorem outside_matching : OutsideMatching outside port after := by
  intro p q
  constructor
  · intro h
    have eq := region_of_reachable h
    have terminalLabels : ∀ p q : Fin 6,
        region (port p) = region (port q) → q = p ∨ q = after p := by decide +kernel
    exact terminalLabels p q eq
  · rintro (rfl | rfl)
    · rfl
    · exact paired_strands p

theorem matching_planar : L0RimCoclosure.FullMatching after := by
  unfold L0RimCoclosure.FullMatching Function.Involutive
    GoertzelV24HexagonPairingTargetAwareBoundary.IsNoncrossingMatching
    GoertzelV24HexagonPairingTargetAwareBoundary.ChordsCross
  decide +kernel

theorem old_connected (p q : Fin 6) :
    (splice outside port before).Reachable (port p) (port q) := by
  have connected : (joined after).Connected := by decide +kernel
  exact (terminal_reachable_iff outside port after outside_matching p q).mpr (connected p q)

/-- Literal graph equality on all forty ambient vertices. These statements
retain the other current components and the uncoloured closing path. -/
theorem old_graph : splice outside port before = closedField initial := by
  ext x y
  revert x y
  decide +kernel

theorem new_graph : splice outside port after = closedField afterHex := by
  ext x y
  revert x y
  decide +kernel

/-- The native input supplies the hypotheses of the uniform component
theorem. No successful colouring choice is assumed in this application. -/
theorem actual_closed_component_shrinks (p : Fin 6) :
    {x | (closedField afterHex).Reachable (port p) x} ⊂
      {x | (closedField initial).Reachable (port p) x} := by
  rw [← old_graph,← new_graph]
  exact component_strictly_shrinks outside port after outside_matching matching_planar old_connected p

theorem actual_closed_component_size_decreases (p : Fin 6) :
    {x | (closedField afterHex).Reachable (port p) x}.ncard <
      {x | (closedField initial).Reachable (port p) x}.ncard :=
  Set.ncard_lt_ncard (actual_closed_component_shrinks p)

end Mettapedia.GraphTheory.FourColor.L0HexagonComponentSupply
