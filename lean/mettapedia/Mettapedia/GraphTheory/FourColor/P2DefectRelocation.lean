import Mettapedia.GraphTheory.FourColor.L0SourceParityReturnObstruction
import Mettapedia.GraphTheory.FourColor.L0CanonicalExchangeLocks
import Mettapedia.GraphTheory.FourColor.L0PhysicalCircuitCount
import Mettapedia.GraphTheory.FourColor.L0UnionConfinementObstruction

/-! # Actual P2 defect transport through a shared exterior

Three current maximal component switches move the missing rim to a second
P2 site. The old rim and the new path use the same complete final exterior.
The target is a proper closed incidence map and has the canonical second
word after reversing its path and permuting the global palette.

The native rotations and marked areas are independently replayed by the
companion checker. This module does not prove geometric supply of a second
site, universal relocation, or the weak P2 law. -/

namespace Mettapedia.GraphTheory.FourColor.P2DefectRelocation

open IncidenceKempeSwitch FullereneL0ColourContract
open GoertzelV24PortTangleGluing.PortTangle
open L0CanonicalExchangeLocks

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

abbrev Edge := Fin 84
abbrev Vertex := Fin 58
namespace Old
export L0SourceParityReturnObstruction (inc field a1)
end Old

def cutVertices : Finset Vertex := {2, 4, 5, 23, 24, 25, 26, 27}
def commonEdges : Finset Edge := {0, 1, 2, 3, 4, 5, 7, 9, 10, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 83, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 78, 79, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 81, 75, 76, 80, 77, 82}
def inc (e : Edge) : Finset Vertex := Old.inc e \ cutVertices
abbrev common := graph inc commonEdges
instance : DecidableRel common.Adj := IncidenceKempeSwitch.graphDecidableRel _ _
abbrev Field := common.Coloring (Fin 3)

def neighbours : Edge → List Edge := ![[1, 2, 15, 18], [0, 2, 67, 68], [0, 1, 69, 70], [4, 5, 9, 10], [3, 5, 36, 38], [3, 4, 49, 51], [], [24, 26], [], [3, 10, 33, 35], [3, 9, 52, 54], [], [16, 27], [], [], [0, 16, 17, 18], [12, 15, 17, 27], [15, 16, 39, 40], [0, 15, 19, 20], [18, 20, 21, 22], [18, 19, 26, 27], [19, 22, 23, 83], [19, 21, 70, 77], [21, 24, 25, 83], [7, 23, 25, 26], [23, 24, 60, 61], [7, 20, 24, 27], [12, 16, 20, 26], [29, 30, 31, 32], [28, 30], [28, 29, 56, 57], [28, 32, 33, 34], [28, 31, 54, 55], [9, 31, 34, 35], [31, 33], [9, 33, 36, 37], [4, 35, 37, 38], [35, 36, 39, 41], [4, 36, 47, 48], [17, 37, 40, 41], [17, 39, 48, 68], [37, 39], [], [], [], [], [58, 60], [38, 48, 49, 50], [38, 40, 47, 68], [5, 47, 50, 51], [47, 49, 65, 67], [5, 49, 52, 53], [10, 51, 53, 54], [51, 52, 63, 64], [10, 32, 52, 55], [32, 54, 75, 76], [30, 57, 58, 59], [30, 56, 76, 80], [46, 56, 59, 60], [56, 58, 62, 79], [25, 46, 58, 61], [25, 60, 62, 78], [59, 61, 78, 79], [53, 64, 65, 66], [53, 63, 74, 75], [50, 63, 66, 67], [63, 65, 69, 71], [1, 50, 65, 68], [1, 40, 48, 67], [2, 66, 70, 71], [2, 22, 69, 77], [66, 69, 72, 73], [71, 73, 74, 81], [71, 72, 77, 82], [64, 72, 75, 81], [55, 64, 74, 76], [55, 57, 75, 80], [22, 70, 73, 82], [61, 62], [59, 62], [57, 76], [72, 74], [73, 77], [21, 23]]
private theorem neighbours_iff : ∀ e f, common.Adj e f ↔ f ∈ neighbours e := by
  decide +kernel

private theorem old_adjacency {e f : Edge} (h : common.Adj e f) :
    L0SourceParityReturnObstruction.exterior.Adj e f := by
  refine ⟨h.1, Finset.mem_univ _, Finset.mem_univ _, ?_⟩
  obtain ⟨v,hv⟩ := h.2.2.2
  exact ⟨v,Finset.mem_inter.mpr
    ⟨(Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).1).1,
     (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).1⟩⟩

def initial : Field := SimpleGraph.Coloring.mk Old.a1 (by
  intro e f h
  exact (Old.field 1).valid (old_adjacency h))

theorem initial_restriction (e : Edge) : initial e = Old.field 1 e := rfl
def value0 : Edge → Fin 3 := Old.a1
theorem initial_apply (e : Edge) : initial e = value0 e := rfl

def route0 : List Edge := [12, 16, 15, 18, 20, 26, 24, 25, 60, 58, 59, 62, 78]
private theorem route0_good : route0.IsChain common.Adj ∧
    (∀ e ∈ route0, initial e = 0 ∨ initial e = 1) ∧
    (∀ e ∈ route0, ∀ f, common.Adj e f →
      initial f = 0 ∨ initial f = 1 → f ∈ route0) ∧
    (78 : Edge) ∈ route0 := by
  simp only [initial_apply, neighbours_iff]
  decide +kernel

def component0 : (initial.bicoloredSubgraph 0 1).ConnectedComponent :=
  (initial.bicoloredSubgraph 0 1).connectedComponentMk
    ⟨78,route0_good.2.1 78 route0_good.2.2.2⟩

theorem component0_membership (e : Edge) :
    e ∈ initial.kempeComponentSet 0 1 component0 ↔ e ∈ route0 :=
  initial.kempe_component_iff_mem_chain 0 1 component0 route0
    route0_good.1 route0_good.2.1 route0_good.2.2.1 route0_good.2.2.2
    (initial.mem_kempeComponentSet_self (route0_good.2.1 78 route0_good.2.2.2)) e

def c1 : Field := initial.swapOnKempeComponent 0 1 component0
def value1 (e : Edge) : Fin 3 :=
  if e ∈ route0 then Equiv.swap 0 1 (value0 e) else value0 e

theorem c1_apply (e : Edge) : c1 e = value1 e := by
  classical
  change (if e ∈ initial.kempeComponentSet 0 1 component0 then _ else _) = _
  simp only [component0_membership, initial_apply, value1]

theorem actual_step0 : common.KempeStep initial c1 :=
  ⟨0,1,component0,rfl⟩

def route1 : List Edge := [34, 31, 32, 54, 52, 51, 49, 50, 67, 68, 48, 38, 4, 3, 9, 35, 37, 39, 17, 15, 0, 2, 69, 66, 63, 64, 75, 76, 80]
private theorem route1_good : route1.IsChain common.Adj ∧
    (∀ e ∈ route1, c1 e = 1 ∨ c1 e = 2) ∧
    (∀ e ∈ route1, ∀ f, common.Adj e f →
      c1 f = 1 ∨ c1 f = 2 → f ∈ route1) ∧
    (80 : Edge) ∈ route1 := by
  simp only [c1_apply, neighbours_iff]
  decide +kernel

def component1 : (c1.bicoloredSubgraph 1 2).ConnectedComponent :=
  (c1.bicoloredSubgraph 1 2).connectedComponentMk
    ⟨80,route1_good.2.1 80 route1_good.2.2.2⟩

theorem component1_membership (e : Edge) :
    e ∈ c1.kempeComponentSet 1 2 component1 ↔ e ∈ route1 :=
  c1.kempe_component_iff_mem_chain 1 2 component1 route1
    route1_good.1 route1_good.2.1 route1_good.2.2.1 route1_good.2.2.2
    (c1.mem_kempeComponentSet_self (route1_good.2.1 80 route1_good.2.2.2)) e

def c2 : Field := c1.swapOnKempeComponent 1 2 component1
def value2 (e : Edge) : Fin 3 :=
  if e ∈ route1 then Equiv.swap 1 2 (value1 e) else value1 e

theorem c2_apply (e : Edge) : c2 e = value2 e := by
  classical
  change (if e ∈ c1.kempeComponentSet 1 2 component1 then _ else _) = _
  simp only [component1_membership, c1_apply, value2]

theorem actual_step1 : common.KempeStep c1 c2 :=
  ⟨1,2,component1,rfl⟩

def route2 : List Edge := [7, 26, 27, 16, 15, 18, 19, 21, 23, 25, 61, 62, 79]
private theorem route2_good : route2.IsChain common.Adj ∧
    (∀ e ∈ route2, c2 e = 0 ∨ c2 e = 2) ∧
    (∀ e ∈ route2, ∀ f, common.Adj e f →
      c2 f = 0 ∨ c2 f = 2 → f ∈ route2) ∧
    (79 : Edge) ∈ route2 := by
  simp only [c2_apply, neighbours_iff]
  decide +kernel

def component2 : (c2.bicoloredSubgraph 0 2).ConnectedComponent :=
  (c2.bicoloredSubgraph 0 2).connectedComponentMk
    ⟨79,route2_good.2.1 79 route2_good.2.2.2⟩

theorem component2_membership (e : Edge) :
    e ∈ c2.kempeComponentSet 0 2 component2 ↔ e ∈ route2 :=
  c2.kempe_component_iff_mem_chain 0 2 component2 route2
    route2_good.1 route2_good.2.1 route2_good.2.2.1 route2_good.2.2.2
    (c2.mem_kempeComponentSet_self (route2_good.2.1 79 route2_good.2.2.2)) e

def c3 : Field := c2.swapOnKempeComponent 0 2 component2
def value3 (e : Edge) : Fin 3 :=
  if e ∈ route2 then Equiv.swap 0 2 (value2 e) else value2 e

theorem c3_apply (e : Edge) : c3 e = value3 e := by
  classical
  change (if e ∈ c2.kempeComponentSet 0 2 component2 then _ else _) = _
  simp only [component2_membership, c2_apply, value3]

theorem actual_step2 : common.KempeStep c2 c3 :=
  ⟨0,2,component2,rfl⟩

theorem transport_history : Relation.ReflTransGen common.KempeStep initial c3 :=
  ((Relation.ReflTransGen.single actual_step0).tail actual_step1).tail actual_step2

theorem routes_retained :
    (∀ e ∈ route0, e ∈ commonEdges) ∧
    (∀ e ∈ route1, e ∈ commonEdges) ∧
    (∀ e ∈ route2, e ∈ commonEdges) := by
  decide +kernel

theorem common_edge_count : commonEdges.card = 75 := by decide +kernel

theorem common_vertex_count : (Finset.univ.biUnion inc).card = 46 := by decide +kernel

def oldPort (p : Fin 6) : Edge := ⟨78+p.val,by omega⟩
def newPort : Fin 6 → Edge := ![7, 12, 41, 34, 29, 46]
def tait (c : Fin 3) := ![red,blue,purple] c
def oldWord : Word := fun p => tait (c3 (oldPort p))
def newWord : Word := fun p => tait (c3 (newPort p))

theorem source_canonical : (fun p => tait (initial (oldPort p))) =
    L0PhysicalCircuitCount.fieldWord true := by
  funext p
  fin_cases p <;> decide +kernel

theorem old_rim : NewExtension oldWord
    ![purple,blue,purple,red,purple,blue,purple,red,red] := by
  unfold NewExtension oldWord
  simp only [c3_apply]
  decide +kernel

theorem new_path : OldExtension newWord ![blue,red,purple] := by
  unfold OldExtension newWord
  simp only [c3_apply]
  decide +kernel

theorem both_local_witnesses :
    Nonempty (Col expanded oldWord) ∧ Nonempty (Col old newWord) := by
  exact ⟨⟨newField oldWord _, (new_proper_iff _ _).mpr old_rim, rfl⟩,
    ⟨oldField newWord _,(old_proper_iff _ _).mpr new_path,rfl⟩⟩

abbrev TargetEdge := Fin 87
def commonOldEdge : Fin 75 → Edge := ![0, 1, 2, 3, 4, 5, 7, 9, 10, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 83, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 78, 79, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 81, 75, 76, 80, 77, 82]
def targetInc : TargetEdge → Finset Vertex := ![{0, 4}, {0, 35}, {0, 37}, {1, 2}, {1, 17}, {1, 22}, {9, 54}, {2, 15}, {2, 24}, {11, 56}, {3, 4}, {3, 11}, {3, 18}, {4, 5}, {5, 6}, {5, 10}, {6, 7}, {6, 45}, {7, 8}, {7, 53}, {8, 9}, {8, 29}, {9, 10}, {10, 11}, {12, 13}, {12, 55}, {12, 26}, {13, 14}, {13, 25}, {14, 15}, {14, 57}, {15, 16}, {16, 17}, {16, 19}, {17, 20}, {18, 19}, {18, 36}, {19, 57}, {28, 54}, {20, 21}, {20, 36}, {21, 22}, {21, 34}, {22, 23}, {23, 24}, {23, 32}, {24, 25}, {25, 42}, {26, 27}, {26, 43}, {27, 28}, {27, 31}, {28, 29}, {29, 30}, {30, 31}, {30, 46}, {31, 48}, {32, 33}, {32, 41}, {33, 34}, {33, 38}, {34, 35}, {35, 36}, {37, 38}, {37, 45}, {38, 39}, {39, 40}, {39, 44}, {40, 41}, {40, 50}, {41, 42}, {42, 43}, {43, 49}, {44, 45}, {44, 52}, {46, 47}, {47, 48}, {48, 49}, {49, 50}, {50, 51}, {51, 52}, {52, 53}, {46, 53}, {47, 51}, {54, 55}, {55, 56}, {56, 57}]
def targetNeighbours : TargetEdge → List TargetEdge := ![[1, 2, 10, 13], [0, 2, 61, 62], [0, 1, 63, 64], [4, 5, 7, 8], [3, 5, 32, 34], [3, 4, 41, 43], [20, 22, 38, 84], [3, 8, 29, 31], [3, 7, 44, 46], [11, 23, 85, 86], [0, 11, 12, 13], [9, 10, 12, 23], [10, 11, 35, 36], [0, 10, 14, 15], [13, 15, 16, 17], [13, 14, 22, 23], [14, 17, 18, 19], [14, 16, 64, 73], [16, 19, 20, 21], [16, 18, 81, 82], [6, 18, 21, 22], [18, 20, 52, 53], [6, 15, 20, 23], [9, 11, 15, 22], [25, 26, 27, 28], [24, 26, 84, 85], [24, 25, 48, 49], [24, 28, 29, 30], [24, 27, 46, 47], [7, 27, 30, 31], [27, 29, 37, 86], [7, 29, 32, 33], [4, 31, 33, 34], [31, 32, 35, 37], [4, 32, 39, 40], [12, 33, 36, 37], [12, 35, 40, 62], [30, 33, 35, 86], [6, 50, 52, 84], [34, 40, 41, 42], [34, 36, 39, 62], [5, 39, 42, 43], [39, 41, 59, 61], [5, 41, 44, 45], [8, 43, 45, 46], [43, 44, 57, 58], [8, 28, 44, 47], [28, 46, 70, 71], [26, 49, 50, 51], [26, 48, 71, 72], [38, 48, 51, 52], [48, 50, 54, 56], [21, 38, 50, 53], [21, 52, 54, 55], [51, 53, 55, 56], [53, 54, 75, 82], [51, 54, 76, 77], [45, 58, 59, 60], [45, 57, 68, 70], [42, 57, 60, 61], [57, 59, 63, 65], [1, 42, 59, 62], [1, 36, 40, 61], [2, 60, 64, 65], [2, 17, 63, 73], [60, 63, 66, 67], [65, 67, 68, 69], [65, 66, 73, 74], [58, 66, 69, 70], [66, 68, 78, 79], [47, 58, 68, 71], [47, 49, 70, 72], [49, 71, 77, 78], [17, 64, 67, 74], [67, 73, 80, 81], [55, 76, 82, 83], [56, 75, 77, 83], [56, 72, 76, 78], [69, 72, 77, 79], [69, 78, 80, 83], [74, 79, 81, 83], [19, 74, 80, 82], [19, 55, 75, 81], [75, 76, 79, 80], [6, 25, 38, 85], [9, 25, 84, 86], [9, 30, 37, 85]]
abbrev target := graph targetInc Finset.univ
instance : DecidableRel target.Adj := IncidenceKempeSwitch.graphDecidableRel _ _

def targetValue (e : TargetEdge) : Fin 3 :=
  if h : e.val < 75 then value3 (commonOldEdge ⟨e.val,h⟩)
  else if h : e.val < 84 then
    ![2,1,2,0,2,1,2,0,0] ⟨e.val-75,by omega⟩
  else ![1,0,2] ⟨e.val-84,by omega⟩

def startingClosedMap : L0SourceParityReturnObstruction.sewn.Coloring (Fin 3) :=
  L0UnionConfinementObstruction.before

theorem source_closed_readback (e : Fin 75) :
    startingClosedMap ((commonOldEdge e).castLE (by decide)) = initial (commonOldEdge e) := by
  rw [initial_restriction]
  exact L0UnionConfinementObstruction.before_reads_exterior (commonOldEdge e)

private theorem targetNeighbours_iff : ∀ e f, target.Adj e f ↔ f ∈ targetNeighbours e := by
  decide +kernel
private theorem target_valid : ∀ e f, f ∈ targetNeighbours e → targetValue e ≠ targetValue f := by
  decide +kernel

def targetField : target.Coloring (Fin 3) := SimpleGraph.Coloring.mk targetValue (by
  intro e f adj
  exact target_valid e f ((targetNeighbours_iff e f).mp adj))

theorem target_edges_two : ∀ e, (targetInc e).card = 2 := by decide +kernel

theorem target_cubic : ∀ v : Vertex,
    (Finset.univ.filter fun e => v ∈ targetInc e).card = 3 := by decide +kernel

def canonicalTargetField : target.Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk (fun e => Equiv.swap (0 : Fin 3) 1 (targetField e)) (by
    intro e f h same
    exact targetField.valid h ((Equiv.swap (0 : Fin 3) 1).injective same))

theorem shared_exterior (e : Fin 75) :
    targetField (e.castLE (by decide)) = c3 (commonOldEdge e) := by
  change targetValue _ = _
  rw [c3_apply]
  simp [targetValue,e.isLt]

def targetPort : Fin 6 → TargetEdge := ![6, 9, 37, 30, 25, 38]
def reversePort (p : Fin 6) : Fin 6 := p+3
def canonicalWord : Word := fun p =>
  tait (canonicalTargetField (targetPort (reversePort p)))

theorem canonical_target : canonicalWord = L0PhysicalCircuitCount.fieldWord true := by
  funext p
  fin_cases p <;> decide +kernel

theorem canonical_path : OldExtension canonicalWord ![purple,blue,red] := by
  rw [canonical_target]
  decide +kernel

theorem target_old_rim_reading : ∀ e : Fin 9,
    tait (targetField ⟨75+e.val,by omega⟩) =
      ![purple,blue,purple,red,purple,blue,purple,red,red] e := by
  intro e
  fin_cases e <;> decide +kernel

theorem target_path_reading : ∀ e : Fin 3,
    tait (canonicalTargetField ⟨86-e.val,by omega⟩) = ![purple,blue,red] e := by
  intro e
  fin_cases e <;> decide +kernel

def outsideVertices : Finset Vertex := Finset.univ.biUnion inc
def retainedVertex : Vertex → Vertex := ![0, 1, 0, 2, 0, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 0, 0, 0, 0, 0, 0, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 0, 0, 0, 44, 45]
def rimVertex : Fin 8 → Vertex := ![46, 47, 48, 49, 50, 51, 52, 53]
def pathVertex : Fin 4 → Vertex := ![54, 55, 56, 57]

def assembledVertex : {v : Vertex // v ∈ outsideVertices} ⊕ (Fin 8 ⊕ Fin 4) → Vertex
  | .inl v => retainedVertex v
  | .inr (.inl v) => rimVertex v
  | .inr (.inr v) => pathVertex v

theorem assembledVertex_bijective : Function.Bijective assembledVertex := by
  decide +kernel

theorem common_edge_bijection : Function.Injective commonOldEdge ∧
    Finset.univ.image commonOldEdge = commonEdges := by
  decide +kernel

def assembledCommonInc (e : Fin 75) : Finset Vertex :=
  ((inc (commonOldEdge e)).image retainedVertex ∪
    (Finset.univ.filter fun p => oldPort p = commonOldEdge e).image
      (fun p => rimVertex (newVert (.inr p)))) ∪
    (Finset.univ.filter fun p => newPort p = commonOldEdge e).image
      (fun p => pathVertex (oldVert (.inr p)))

theorem target_common_incidence : ∀ e : Fin 75,
    targetInc (e.castLE (by decide)) = assembledCommonInc e := by
  decide +kernel

theorem target_rim_incidence : ∀ e : Fin 9,
    targetInc ⟨75+e.val,by omega⟩ = {rimVertex (newStart e),rimVertex (newEnd e)} := by
  decide +kernel

theorem target_path_incidence : ∀ e : Fin 3,
    targetInc ⟨84+e.val,by omega⟩ = {pathVertex e.castSucc,pathVertex e.succ} := by
  decide +kernel

/-- The vertex bijection, literal incidences and shared complete field
identify the target with the two-piece reconstruction. -/
theorem faithful_target_surgery :
    Function.Bijective assembledVertex ∧
    (Function.Injective commonOldEdge ∧ Finset.univ.image commonOldEdge = commonEdges) ∧
    (∀ e : Fin 75, targetInc (e.castLE (by decide)) = assembledCommonInc e) ∧
    (∀ e : Fin 9, targetInc ⟨75+e.val,by omega⟩ =
      {rimVertex (newStart e),rimVertex (newEnd e)}) ∧
    (∀ e : Fin 3, targetInc ⟨84+e.val,by omega⟩ =
      {pathVertex e.castSucc,pathVertex e.succ}) ∧
    (∀ e : Fin 75, targetField (e.castLE (by decide)) = c3 (commonOldEdge e)) :=
  ⟨assembledVertex_bijective,common_edge_bijection,target_common_incidence,
    target_rim_incidence,target_path_incidence,shared_exterior⟩

/-- All witnesses share the actual final common field. The target is a
proper colouring of the complete closed incidence map, rather than a
separately selected boundary assignment. -/
theorem actual_relocation :
    ∃ s : L0SourceParityReturnObstruction.sewn.Coloring (Fin 3),
      (∀ e : Fin 75, s ((commonOldEdge e).castLE (by decide)) = initial (commonOldEdge e)) ∧
    ∃ c : Field, Relation.ReflTransGen common.KempeStep initial c ∧
      (∃ x, NewExtension (fun p => tait (c (oldPort p))) x) ∧
      (∃ x, OldExtension (fun p => tait (c (newPort p))) x) ∧
      ∃ d : target.Coloring (Fin 3),
        (∀ e : Fin 75, d (e.castLE (by decide)) = c (commonOldEdge e)) ∧
        (fun p => tait (Equiv.swap (0 : Fin 3) 1
          (d (targetPort (reversePort p))))) = L0PhysicalCircuitCount.fieldWord true := by
  refine ⟨startingClosedMap,source_closed_readback,c3,transport_history,
    ⟨_,old_rim⟩,⟨_,new_path⟩,targetField,
    shared_exterior,?_⟩
  exact canonical_target

end
end Mettapedia.GraphTheory.FourColor.P2DefectRelocation
