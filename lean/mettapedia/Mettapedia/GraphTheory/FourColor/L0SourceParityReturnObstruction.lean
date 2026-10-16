import Mettapedia.GraphTheory.FourColor.L0PathKempeLift
import Mettapedia.GraphTheory.FourColor.IncidenceKempeSwitch
import Mettapedia.GraphTheory.Kempe.ChainCount

/-! # A Ready-free return can change sewn-source formation parity

One literal exterior has a seven-component history avoiding the finishing
domain at every recorded field. Both endpoints colour the smaller path,
but their complete source circuit totals have opposite parity. Thus the
source parity theorem cannot be applied using only endpoint path witnesses.

The finite witness is one initial field and seven component lists.
The eight recorded fields are cached explicitly to avoid re-evaluating
earlier switches during kernel checking; each is checked against its
predecessor. No colouring census is stored. Native rotations and the exact ordered sewing are independently
replayed. This is not an obstruction to unrestricted L₀: a separate
two-component history reconstructs its literal larger rim.
-/

namespace Mettapedia.GraphTheory.FourColor.L0SourceParityReturnObstruction

open IncidenceKempeSwitch FullereneL0ColourContract L0PathKempeLift
open GoertzelV24ForkInterfaceSupport
open GoertzelV24PortTangleGluing.PortTangle
open L0CanonicalObstruction L0RimCoclosure GoertzelV24KauffmanParity

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

abbrev Edge := Fin 84
abbrev Vertex := Fin 58
def inc : Edge → Finset Vertex := ![{0, 7}, {0, 44}, {0, 46}, {1, 3}, {1, 20}, {1, 31}, {2, 5}, {2, 12}, {2, 27}, {3, 18}, {3, 33}, {4, 5}, {4, 14}, {4, 23}, {5, 25}, {6, 7}, {6, 14}, {6, 21}, {7, 8}, {8, 9}, {8, 13}, {9, 10}, {9, 57}, {10, 11}, {11, 12}, {11, 38}, {12, 13}, {13, 14}, {15, 16}, {15, 26}, {15, 35}, {16, 17}, {16, 34}, {17, 18}, {17, 24}, {18, 19}, {19, 20}, {19, 22}, {20, 29}, {21, 22}, {21, 45}, {22, 23}, {23, 24}, {24, 25}, {25, 26}, {26, 27}, {27, 37}, {29, 30}, {29, 45}, {30, 31}, {30, 43}, {31, 32}, {32, 33}, {32, 41}, {33, 34}, {34, 51}, {35, 36}, {35, 52}, {36, 37}, {36, 40}, {37, 38}, {38, 39}, {39, 40}, {41, 42}, {41, 50}, {42, 43}, {42, 47}, {43, 44}, {44, 45}, {46, 47}, {46, 57}, {47, 48}, {48, 49}, {48, 56}, {49, 50}, {50, 51}, {51, 52}, {56, 57}, {39}, {40}, {52}, {49}, {56}, {10}]
abbrev exterior := graph inc Finset.univ
instance : DecidableRel exterior.Adj := by unfold exterior; infer_instance
abbrev Field := exterior.Coloring (Fin 3)

/-- Sparse adjacency is checked against the literal incidence once. -/
def neighbours : Edge → List Edge := ![[1, 2, 15, 18], [0, 2, 67, 68], [0, 1, 69, 70], [4, 5, 9, 10], [3, 5, 36, 38], [3, 4, 49, 51], [7, 8, 11, 14], [6, 8, 24, 26], [6, 7, 45, 46], [3, 10, 33, 35], [3, 9, 52, 54], [6, 12, 13, 14], [11, 13, 16, 27], [11, 12, 41, 42], [6, 11, 43, 44], [0, 16, 17, 18], [12, 15, 17, 27], [15, 16, 39, 40], [0, 15, 19, 20], [18, 20, 21, 22], [18, 19, 26, 27], [19, 22, 23, 83], [19, 21, 70, 77], [21, 24, 25, 83], [7, 23, 25, 26], [23, 24, 60, 61], [7, 20, 24, 27], [12, 16, 20, 26], [29, 30, 31, 32], [28, 30, 44, 45], [28, 29, 56, 57], [28, 32, 33, 34], [28, 31, 54, 55], [9, 31, 34, 35], [31, 33, 42, 43], [9, 33, 36, 37], [4, 35, 37, 38], [35, 36, 39, 41], [4, 36, 47, 48], [17, 37, 40, 41], [17, 39, 48, 68], [13, 37, 39, 42], [13, 34, 41, 43], [14, 34, 42, 44], [14, 29, 43, 45], [8, 29, 44, 46], [8, 45, 58, 60], [38, 48, 49, 50], [38, 40, 47, 68], [5, 47, 50, 51], [47, 49, 65, 67], [5, 49, 52, 53], [10, 51, 53, 54], [51, 52, 63, 64], [10, 32, 52, 55], [32, 54, 75, 76], [30, 57, 58, 59], [30, 56, 76, 80], [46, 56, 59, 60], [56, 58, 62, 79], [25, 46, 58, 61], [25, 60, 62, 78], [59, 61, 78, 79], [53, 64, 65, 66], [53, 63, 74, 75], [50, 63, 66, 67], [63, 65, 69, 71], [1, 50, 65, 68], [1, 40, 48, 67], [2, 66, 70, 71], [2, 22, 69, 77], [66, 69, 72, 73], [71, 73, 74, 81], [71, 72, 77, 82], [64, 72, 75, 81], [55, 64, 74, 76], [55, 57, 75, 80], [22, 70, 73, 82], [61, 62], [59, 62], [57, 76], [72, 74], [73, 77], [21, 23]]
private theorem neighbours_iff : ∀ e f, exterior.Adj e f ↔ f ∈ neighbours e := by decide +kernel
def initialAssignment : Edge → Fin 3 := ![2, 1, 0, 1, 2, 0, 1, 2, 0, 2, 0, 0, 1, 2, 2, 1, 0, 2, 0, 2, 1, 1, 0, 2, 1, 0, 0, 2, 0, 2, 1, 1, 2, 0, 2, 1, 0, 2, 1, 0, 1, 1, 0, 1, 0, 1, 2, 0, 2, 2, 1, 1, 2, 0, 1, 0, 2, 0, 0, 1, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 1, 0, 2, 1, 2, 1, 2, 2, 1, 0, 0]
def pairs : Fin 7 → Fin 3 × Fin 3 := ![(0,1), (0,2), (0,1), (0,2), (1,2), (0,1), (1,2)]
def chains : Fin 7 → List Edge := ![[78, 62, 59, 58, 60, 25, 24, 26, 20, 18, 15, 16, 12, 11, 6, 8, 45, 44, 43, 42, 41, 39, 40, 68, 1, 2, 70, 22, 21, 83], [78, 61, 60, 46, 45, 29, 28, 32, 55, 75, 74, 72, 71, 69, 70, 77, 82], [81, 72, 73, 77, 22, 21, 83], [82, 73, 71, 69, 70, 22, 19, 20, 27, 12, 13, 41, 37, 36, 4, 5, 49, 47, 48, 40, 17, 15, 0, 1, 67, 65, 63, 53, 52, 10, 9, 33, 34, 43, 14, 6, 7, 24, 23, 83], [78, 62, 79], [78, 61, 25, 23, 21, 19, 18, 0, 2, 70, 77, 82], [80, 76, 55, 54, 10, 3, 5, 51, 53, 64, 74, 72, 73, 82]]

def a1 : Edge → Fin 3 := ![2, 0, 1, 1, 2, 0, 0, 2, 1, 2, 0, 1, 0, 2, 2, 0, 1, 2, 1, 2, 0, 0, 1, 2, 0, 1, 1, 2, 0, 2, 1, 1, 2, 0, 2, 1, 0, 2, 1, 1, 0, 0, 1, 0, 1, 0, 2, 0, 2, 2, 1, 1, 2, 0, 1, 0, 2, 0, 1, 0, 0, 2, 1, 2, 1, 0, 1, 2, 1, 2, 0, 0, 2, 1, 0, 2, 1, 2, 0, 2, 2, 1, 0, 1]

def a2 : Edge → Fin 3 := ![2, 0, 1, 1, 2, 0, 0, 2, 1, 2, 0, 1, 0, 2, 2, 0, 1, 2, 1, 2, 0, 0, 1, 2, 0, 1, 1, 2, 2, 0, 1, 1, 0, 0, 2, 1, 0, 2, 1, 1, 0, 0, 1, 0, 1, 2, 0, 0, 2, 2, 1, 1, 2, 0, 1, 2, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 1, 0, 2, 2, 0, 1, 2, 0, 1, 0, 2, 2, 2, 1, 2, 1]

def a3 : Edge → Fin 3 := ![2, 0, 1, 1, 2, 0, 0, 2, 1, 2, 0, 1, 0, 2, 2, 0, 1, 2, 1, 2, 0, 1, 0, 2, 0, 1, 1, 2, 2, 0, 1, 1, 0, 0, 2, 1, 0, 2, 1, 1, 0, 0, 1, 0, 1, 2, 0, 0, 2, 2, 1, 1, 2, 0, 1, 2, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 1, 0, 2, 2, 1, 0, 2, 0, 1, 1, 2, 2, 2, 0, 2, 0]

def a4 : Edge → Fin 3 := ![0, 2, 1, 1, 0, 2, 2, 0, 1, 0, 2, 1, 2, 0, 0, 2, 1, 0, 1, 0, 2, 1, 2, 0, 2, 1, 1, 0, 2, 0, 1, 1, 0, 2, 0, 1, 2, 0, 1, 1, 2, 2, 1, 2, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 1, 2, 2, 0, 1, 0, 2, 0, 1, 0, 1, 2, 1, 0, 1, 2, 0, 0, 1, 2, 2, 0, 1, 1, 2, 2, 2, 0, 0, 2]

def a5 : Edge → Fin 3 := ![0, 2, 1, 1, 0, 2, 2, 0, 1, 0, 2, 1, 2, 0, 0, 2, 1, 0, 1, 0, 2, 1, 2, 0, 2, 1, 1, 0, 2, 0, 1, 1, 0, 2, 0, 1, 2, 0, 1, 1, 2, 2, 1, 2, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 1, 2, 2, 0, 1, 0, 2, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 0, 1, 2, 2, 0, 1, 1, 1, 1, 2, 0, 0, 2]

def a6 : Edge → Fin 3 := ![1, 2, 0, 1, 0, 2, 2, 0, 1, 0, 2, 1, 2, 0, 0, 2, 1, 0, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 1, 0, 2, 0, 1, 2, 0, 1, 1, 2, 2, 1, 2, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 1, 2, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 1, 0, 1, 2, 2, 0, 1, 0, 0, 1, 2, 0, 1, 2]

def a7 : Edge → Fin 3 := ![1, 2, 0, 2, 0, 1, 2, 0, 1, 0, 1, 1, 2, 0, 0, 2, 1, 0, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 1, 0, 2, 0, 1, 2, 0, 1, 1, 2, 2, 1, 2, 1, 2, 0, 2, 0, 0, 1, 2, 0, 1, 2, 1, 2, 0, 1, 0, 2, 1, 2, 0, 2, 2, 1, 0, 1, 2, 1, 0, 2, 1, 1, 0, 2, 0, 0, 1, 1, 0, 2, 2]

def assignments : Fin 8 → Edge → Fin 3 := ![initialAssignment, a1, a2, a3, a4, a5, a6, a7]

private theorem assignments_valid : ∀ s e, ∀ f ∈ neighbours e, assignments s e ≠ assignments s f := by
  decide +kernel

def field (s : Fin 8) : Field := _root_.SimpleGraph.Coloring.mk (assignments s) (by
  intro e f adj
  exact assignments_valid s e f ((neighbours_iff e f).mp adj))
def port (p : Fin 6) : Edge := ⟨78+p.val,by omega⟩
def taitWord (a : Edge → Fin 3) : Word := fun p => ![red,blue,purple] (a (port p))

private theorem roots_active : ∀ i : Fin 7,
    field i.castSucc (chains i).head! = (pairs i).1 ∨
      field i.castSucc (chains i).head! = (pairs i).2 := by decide +kernel

def component (i : Fin 7) :
    ((field i.castSucc).bicoloredSubgraph (pairs i).1 (pairs i).2).ConnectedComponent :=
  ((field i.castSucc).bicoloredSubgraph (pairs i).1 (pairs i).2).connectedComponentMk
    ⟨(chains i).head!, roots_active i⟩

set_option synthInstance.maxSize 2048 in
private theorem chains_good : ∀ i : Fin 7,
    (chains i).IsChain exterior.Adj ∧
    (∀ e ∈ chains i, field i.castSucc e = (pairs i).1 ∨ field i.castSucc e = (pairs i).2) ∧
    (∀ e ∈ chains i, ∀ z, exterior.Adj e z →
      field i.castSucc z = (pairs i).1 ∨ field i.castSucc z = (pairs i).2 → z ∈ chains i) ∧
    (chains i).head! ∈ chains i := by
  have checked : ∀ i : Fin 7,
    (chains i).IsChain (fun e f => f ∈ neighbours e) ∧
    (∀ e ∈ chains i, field i.castSucc e = (pairs i).1 ∨ field i.castSucc e = (pairs i).2) ∧
    (∀ e ∈ chains i, ∀ z, (fun e f => f ∈ neighbours e) e z →
      field i.castSucc z = (pairs i).1 ∨ field i.castSucc z = (pairs i).2 → z ∈ chains i) ∧
    (chains i).head! ∈ chains i := by decide +kernel
  intro i
  obtain ⟨path,active,closed,based⟩ := checked i
  refine ⟨path.imp (fun e f h => (neighbours_iff e f).mpr h),active,?_,based⟩
  intro e he z adjacent hz
  exact closed e he z ((neighbours_iff e z).mp adjacent) hz

/-- Each operation uses its actual whole current component. -/
theorem actual_step (i : Fin 7) :
    field i.succ = (field i.castSucc).swapOnKempeComponent (pairs i).1 (pairs i).2 (component i) := by
  apply DFunLike.ext
  intro e
  rw [(field i.castSucc).swap_apply_of_chain _ _ (component i) (chains i)
    (chains_good i).1 (chains_good i).2.1 (chains_good i).2.2.1
    (chains_good i).2.2.2 ((field i.castSucc).mem_kempeComponentSet_self (roots_active i)) e]
  revert i e
  decide +kernel

theorem no_ready_field (s : Fin 8) : ¬ Ready (taitWord (field s)) := by
  have checked : ∀ s : Fin 8, ¬ FinishingTest (taitWord (field s)) := by decide +kernel
  exact fun h => checked s ((finishingTest_iff _).mpr h)

/-- A genuine exterior move whose new field remains outside Ready. -/
def AvoidingStep (C D : Field) : Prop := exterior.KempeStep C D ∧ ¬ Ready (taitWord D)

theorem avoiding_step (i : Fin 7) : AvoidingStep (field i.castSucc) (field i.succ) :=
  ⟨⟨(pairs i).1,(pairs i).2,component i,actual_step i⟩,no_ready_field _⟩

/-- This finite physical history leaves and returns to the path domain. -/
theorem ready_free_history : Relation.ReflTransGen AvoidingStep (field 0) (field 7) := by
  exact ((((((Relation.ReflTransGen.single (avoiding_step 0)).tail (avoiding_step 1)).tail
    (avoiding_step 2)).tail (avoiding_step 3)).tail (avoiding_step 4)).tail
    (avoiding_step 5)).tail (avoiding_step 6)

theorem endpoint_path_witnesses :
    OldExtension (taitWord (field 0)) ![purple,blue,red] ∧
    OldExtension (taitWord (field 7)) ![blue, red, purple] := by
  decide +kernel

abbrev SourceEdge := Fin 87
def sourceInc : SourceEdge → Finset Vertex := ![{0, 7}, {0, 44}, {0, 46}, {1, 3}, {1, 20}, {1, 31}, {2, 5}, {2, 12}, {2, 27}, {3, 18}, {3, 33}, {4, 5}, {4, 14}, {4, 23}, {5, 25}, {6, 7}, {6, 14}, {6, 21}, {7, 8}, {8, 9}, {8, 13}, {9, 10}, {9, 57}, {10, 11}, {11, 12}, {11, 38}, {12, 13}, {13, 14}, {15, 16}, {15, 26}, {15, 35}, {16, 17}, {16, 34}, {17, 18}, {17, 24}, {18, 19}, {19, 20}, {19, 22}, {20, 29}, {21, 22}, {21, 45}, {22, 23}, {23, 24}, {24, 25}, {25, 26}, {26, 27}, {27, 37}, {29, 30}, {29, 45}, {30, 31}, {30, 43}, {31, 32}, {32, 33}, {32, 41}, {33, 34}, {34, 51}, {35, 36}, {35, 52}, {36, 37}, {36, 40}, {37, 38}, {38, 39}, {39, 40}, {41, 42}, {41, 50}, {42, 43}, {42, 47}, {43, 44}, {44, 45}, {46, 47}, {46, 57}, {47, 48}, {48, 49}, {48, 56}, {49, 50}, {50, 51}, {51, 52}, {56, 57}, {28, 39}, {40, 54}, {52, 53}, {49, 53}, {55, 56}, {10, 28}, {28, 55}, {55, 54}, {54, 53}]
abbrev sewn := graph sourceInc Finset.univ
instance : DecidableRel sewn.Adj := by unfold sewn; infer_instance

def sourceNeighbours : SourceEdge → List SourceEdge := ![[1, 2, 15, 18], [0, 2, 67, 68], [0, 1, 69, 70], [4, 5, 9, 10], [3, 5, 36, 38], [3, 4, 49, 51], [7, 8, 11, 14], [6, 8, 24, 26], [6, 7, 45, 46], [3, 10, 33, 35], [3, 9, 52, 54], [6, 12, 13, 14], [11, 13, 16, 27], [11, 12, 41, 42], [6, 11, 43, 44], [0, 16, 17, 18], [12, 15, 17, 27], [15, 16, 39, 40], [0, 15, 19, 20], [18, 20, 21, 22], [18, 19, 26, 27], [19, 22, 23, 83], [19, 21, 70, 77], [21, 24, 25, 83], [7, 23, 25, 26], [23, 24, 60, 61], [7, 20, 24, 27], [12, 16, 20, 26], [29, 30, 31, 32], [28, 30, 44, 45], [28, 29, 56, 57], [28, 32, 33, 34], [28, 31, 54, 55], [9, 31, 34, 35], [31, 33, 42, 43], [9, 33, 36, 37], [4, 35, 37, 38], [35, 36, 39, 41], [4, 36, 47, 48], [17, 37, 40, 41], [17, 39, 48, 68], [13, 37, 39, 42], [13, 34, 41, 43], [14, 34, 42, 44], [14, 29, 43, 45], [8, 29, 44, 46], [8, 45, 58, 60], [38, 48, 49, 50], [38, 40, 47, 68], [5, 47, 50, 51], [47, 49, 65, 67], [5, 49, 52, 53], [10, 51, 53, 54], [51, 52, 63, 64], [10, 32, 52, 55], [32, 54, 75, 76], [30, 57, 58, 59], [30, 56, 76, 80], [46, 56, 59, 60], [56, 58, 62, 79], [25, 46, 58, 61], [25, 60, 62, 78], [59, 61, 78, 79], [53, 64, 65, 66], [53, 63, 74, 75], [50, 63, 66, 67], [63, 65, 69, 71], [1, 50, 65, 68], [1, 40, 48, 67], [2, 66, 70, 71], [2, 22, 69, 77], [66, 69, 72, 73], [71, 73, 74, 81], [71, 72, 77, 82], [64, 72, 75, 81], [55, 64, 74, 76], [55, 57, 75, 80], [22, 70, 73, 82], [61, 62, 83, 84], [59, 62, 85, 86], [57, 76, 81, 86], [72, 74, 80, 86], [73, 77, 84, 85], [21, 23, 78, 84], [78, 82, 83, 85], [79, 82, 84, 86], [79, 80, 81, 85]]
private theorem source_neighbours_iff : ∀ e f, sewn.Adj e f ↔ f ∈ sourceNeighbours e := by decide +kernel
def sourceStage : Fin 2 → Fin 8 := ![0,7]
def pathAssignment : Fin 2 → Fin 3 → Fin 3 := ![![2, 1, 0], ![1, 0, 2]]
def sourceAssignment (s : Fin 2) (e : SourceEdge) : Fin 3 :=
  if h : e.val < 84 then assignments (sourceStage s) ⟨e.val,h⟩
  else pathAssignment s ⟨e.val-84,by omega⟩

private theorem source_valid : ∀ s e, ∀ f ∈ sourceNeighbours e,
    sourceAssignment s e ≠ sourceAssignment s f := by decide +kernel
def sourceField (s : Fin 2) : sewn.Coloring (Fin 3) :=
  _root_.SimpleGraph.Coloring.mk (sourceAssignment s) (by
    intro e f adj
    exact source_valid s e f ((source_neighbours_iff e f).mp adj))

/-- The same complete exterior field is retained at both source sewings. -/
theorem source_reads_exterior (s : Fin 2) (e : Edge) :
    sourceField s ⟨e.val,by omega⟩ = field (sourceStage s) e := by
  change (if h : e.val < 84 then _ else _) = _
  rw [dite_eq_left e.isLt]
  rfl

def count : Fin 2 → Fin 3 → Nat := ![![2,1,3],![3,2,2]]
def sourcePairs : Fin 3 → Fin 3 × Fin 3 := ![(0,1),(0,2),(1,2)]

def sourceChains0 (p : Fin 3) : Fin (count 0 p) → List SourceEdge :=
  match p with
  | 0 => ![[1, 2, 70, 22, 21, 83, 78, 62, 59, 58, 60, 25, 24, 26, 20, 18, 15, 16, 12, 11, 6, 8, 45, 44, 43, 42, 41, 39, 40, 68], [3, 5, 51, 53, 64, 74, 81, 86, 85, 82, 73, 71, 66, 65, 50, 47, 38, 36, 35, 33, 31, 28, 30, 57, 76, 55, 54, 10]]
  | 1 => ![[0, 2, 69, 71, 72, 74, 75, 55, 32, 28, 29, 44, 14, 11, 13, 42, 34, 33, 9, 10, 52, 53, 63, 65, 67, 68, 48, 47, 49, 5, 4, 36, 37, 39, 17, 16, 27, 26, 7, 8, 46, 58, 56, 57, 80, 86, 79, 62, 61, 25, 23, 83, 84, 82, 77, 22, 19, 18]]
  | 2 => ![[0, 1, 67, 50, 49, 51, 52, 54, 32, 31, 34, 43, 14, 6, 7, 24, 23, 21, 19, 20, 27, 12, 13, 41, 37, 35, 9, 3, 4, 38, 48, 40, 17, 15], [29, 30, 56, 59, 79, 85, 84, 78, 61, 60, 46, 45], [63, 64, 75, 76, 80, 81, 72, 73, 77, 70, 69, 66]]

def sourceChains1 (p : Fin 3) : Fin (count 1 p) → List SourceEdge :=
  match p with
  | 0 => ![[0, 2, 70, 77, 73, 71, 66, 63, 53, 52, 10, 9, 35, 37, 39, 17, 16, 27, 26, 7, 8, 46, 58, 59, 79, 85, 84, 78, 61, 25, 23, 21, 19, 18], [4, 5, 49, 50, 67, 68, 48, 38], [11, 13, 42, 34, 31, 32, 55, 75, 74, 81, 80, 57, 30, 29, 44, 14]]
  | 1 => ![[1, 2, 69, 71, 72, 81, 86, 85, 82, 77, 22, 21, 83, 78, 62, 59, 56, 57, 76, 75, 64, 63, 65, 67], [3, 4, 36, 37, 41, 13, 12, 27, 20, 18, 15, 17, 40, 48, 47, 49, 51, 52, 54, 32, 28, 29, 45, 46, 60, 25, 24, 7, 6, 14, 43, 34, 33, 9]]
  | 2 => ![[0, 1, 68, 40, 39, 41, 42, 43, 44, 45, 8, 6, 11, 12, 16, 15], [3, 5, 51, 53, 64, 74, 72, 73, 82, 84, 83, 23, 24, 26, 20, 19, 22, 70, 69, 66, 65, 50, 47, 38, 36, 35, 33, 31, 28, 30, 56, 58, 60, 61, 62, 79, 86, 80, 76, 55, 54, 10]]

def sourceChains (s : Fin 2) (p : Fin 3) : Fin (count s p) → List SourceEdge :=
  match s with
  | 0 => sourceChains0 p
  | 1 => sourceChains1 p

set_option synthInstance.maxSize 2048 in
private theorem source_chains_good : ∀ s p j,
    (sourceChains s p j).IsChain sewn.Adj ∧
    (∀ e ∈ sourceChains s p j, sourceField s e = (sourcePairs p).1 ∨
      sourceField s e = (sourcePairs p).2) ∧
    (∀ e ∈ sourceChains s p j, ∀ z, sewn.Adj e z →
      sourceField s z = (sourcePairs p).1 ∨ sourceField s z = (sourcePairs p).2 →
        z ∈ sourceChains s p j) ∧
    (sourceChains s p j).head! ∈ sourceChains s p j := by
  have checked : ∀ s p j,
    (sourceChains s p j).IsChain (fun e f => f ∈ sourceNeighbours e) ∧
    (∀ e ∈ sourceChains s p j, sourceField s e = (sourcePairs p).1 ∨
      sourceField s e = (sourcePairs p).2) ∧
    (∀ e ∈ sourceChains s p j, ∀ z, (fun e f => f ∈ sourceNeighbours e) e z →
      sourceField s z = (sourcePairs p).1 ∨ sourceField s z = (sourcePairs p).2 →
        z ∈ sourceChains s p j) ∧
    (sourceChains s p j).head! ∈ sourceChains s p j := by decide +kernel
  intro s p j
  obtain ⟨path,active,closed,based⟩ := checked s p j
  refine ⟨path.imp (fun e f h => (source_neighbours_iff e f).mpr h),active,?_,based⟩
  intro e he z adjacent hz
  exact closed e he z ((source_neighbours_iff e z).mp adjacent) hz

private theorem source_chains_disjoint : ∀ s p i j e,
    e ∈ sourceChains s p i → e ∈ sourceChains s p j → i = j := by decide +kernel

private theorem source_chains_cover : ∀ s p e,
    sourceField s e = (sourcePairs p).1 ∨ sourceField s e = (sourcePairs p).2 →
      ∃ j, e ∈ sourceChains s p j := by decide +kernel

/-- A partition into connected, saturated lists checks every source
circuit, including those invisible at the six ports. -/
theorem source_circuit_counts (s : Fin 2) (p : Fin 3) :
    bicoloredComponentCount (sourceField s) (sourcePairs p).1 (sourcePairs p).2 = count s p := by
  unfold bicoloredComponentCount
  simpa using (sourceField s).componentCount_eq_of_chains (sourcePairs p).1 (sourcePairs p).2
    (sourceChains s p) (fun j => (sourceChains s p j).head!)
    (fun j => (source_chains_good s p j).1)
    (fun j => (source_chains_good s p j).2.1)
    (fun j => (source_chains_good s p j).2.2.1)
    (fun j => (source_chains_good s p j).2.2.2)
    (source_chains_disjoint s p) (source_chains_cover s p)

/-- Source circuit totals change from six to seven, although both
endpoints admit the smaller path and every exterior field avoids Ready. -/
theorem opposite_source_parities :
    formationParity (sourceField 0) 0 1 2 = 0 ∧
    formationParity (sourceField 1) 0 1 2 = 1 := by
  have numbers (s : Fin 2) :
      formationCurveCount (sourceField s) 0 1 2 = count s 0 + count s 1 + count s 2 := by
    unfold formationCurveCount
    change bicoloredComponentCount (sourceField s) (sourcePairs 0).1 (sourcePairs 0).2 +
        bicoloredComponentCount (sourceField s) (sourcePairs 1).1 (sourcePairs 1).2 +
        bicoloredComponentCount (sourceField s) (sourcePairs 2).1 (sourcePairs 2).2 = _
    rw [source_circuit_counts,source_circuit_counts,source_circuit_counts]
  unfold formationParity
  rw [numbers 0,numbers 1]
  decide +kernel

/-- A concrete refutation of parity preservation for Ready-free returns.
It does not assert that the input class is permanently blocked. -/
theorem ready_free_return_changes_parity :
    Relation.ReflTransGen AvoidingStep (field 0) (field 7) ∧
    AdmitsPath (taitWord (field 0)) ∧ AdmitsPath (taitWord (field 7)) ∧
    (∀ (s : Fin 2) (e : Edge),
      sourceField s ⟨e.val,by omega⟩ = field (sourceStage s) e) ∧
    formationParity (sourceField 0) 0 1 2 ≠ formationParity (sourceField 1) 0 1 2 := by
  refine ⟨ready_free_history,?_,?_,source_reads_exterior,?_⟩
  · exact (admitsPath_iff _).mpr ⟨_,endpoint_path_witnesses.1⟩
  · exact (admitsPath_iff _).mpr ⟨_,endpoint_path_witnesses.2⟩
  · rw [opposite_source_parities.1,opposite_source_parities.2]
    decide

def repairChains : Fin 2 → List Edge := ![[80, 76, 75, 64, 63, 66, 69, 70, 77, 73, 72, 81], [81, 74, 64, 53, 52, 10, 9, 33, 34, 42, 13, 11, 14, 44, 29, 28, 32, 55, 76, 57, 56, 58, 46, 8, 7, 26, 27, 16, 17, 39, 37, 36, 4, 5, 49, 47, 48, 68, 67, 65, 66, 71, 73, 82]]
def repairPairs : Fin 2 → Fin 3 × Fin 3 := ![(1,2), (0,2)]
def repairAssignment1 : Edge → Fin 3 := ![2, 1, 0, 1, 2, 0, 1, 2, 0, 2, 0, 0, 1, 2, 2, 1, 0, 2, 0, 2, 1, 1, 0, 2, 1, 0, 0, 2, 0, 2, 1, 1, 2, 0, 2, 1, 0, 2, 1, 0, 1, 1, 0, 1, 0, 1, 2, 0, 2, 2, 1, 1, 2, 0, 1, 0, 2, 0, 0, 1, 1, 2, 0, 1, 2, 0, 2, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 1, 1, 2, 1, 2, 0, 0]
def repairAssignment2 : Edge → Fin 3 := ![2, 1, 0, 1, 0, 2, 1, 0, 2, 0, 2, 2, 1, 0, 0, 1, 2, 0, 0, 2, 1, 1, 0, 2, 1, 0, 2, 0, 2, 0, 1, 1, 0, 2, 0, 1, 2, 0, 1, 2, 1, 1, 2, 1, 2, 1, 0, 2, 0, 0, 1, 1, 0, 2, 1, 2, 0, 2, 2, 1, 1, 2, 0, 1, 0, 2, 0, 0, 2, 1, 2, 2, 1, 0, 2, 1, 0, 1, 1, 2, 1, 0, 2, 0]
def repairAssignments : Fin 3 → Edge → Fin 3 :=
  ![initialAssignment,repairAssignment1,repairAssignment2]
private theorem repair_valid : ∀ s e, ∀ f ∈ neighbours e,
    repairAssignments s e ≠ repairAssignments s f := by decide +kernel
def repairField (s : Fin 3) : Field := _root_.SimpleGraph.Coloring.mk (repairAssignments s) (by
  intro e f adj
  exact repair_valid s e f ((neighbours_iff e f).mp adj))

set_option synthInstance.maxSize 2048 in
private theorem repair_good : ∀ i : Fin 2,
    (repairChains i).IsChain exterior.Adj ∧
    (∀ e ∈ repairChains i, repairField i.castSucc e = (repairPairs i).1 ∨
      repairField i.castSucc e = (repairPairs i).2) ∧
    (∀ e ∈ repairChains i, ∀ z, exterior.Adj e z →
      repairField i.castSucc z = (repairPairs i).1 ∨ repairField i.castSucc z = (repairPairs i).2 →
        z ∈ repairChains i) ∧
    (repairChains i).head! ∈ repairChains i := by
  have checked : ∀ i : Fin 2,
    (repairChains i).IsChain (fun e f => f ∈ neighbours e) ∧
    (∀ e ∈ repairChains i, repairField i.castSucc e = (repairPairs i).1 ∨
      repairField i.castSucc e = (repairPairs i).2) ∧
    (∀ e ∈ repairChains i, ∀ z, (fun e f => f ∈ neighbours e) e z →
      repairField i.castSucc z = (repairPairs i).1 ∨ repairField i.castSucc z = (repairPairs i).2 →
        z ∈ repairChains i) ∧
    (repairChains i).head! ∈ repairChains i := by decide +kernel
  intro i
  obtain ⟨path,active,closed,based⟩ := checked i
  refine ⟨path.imp (fun e f h => (neighbours_iff e f).mpr h),active,?_,based⟩
  intro e he z adjacent hz
  exact closed e he z ((neighbours_iff e z).mp adjacent) hz

private theorem repair_root_active : ∀ i : Fin 2,
    repairField i.castSucc (repairChains i).head! = (repairPairs i).1 ∨
      repairField i.castSucc (repairChains i).head! = (repairPairs i).2 := by decide +kernel

def repairComponent (i : Fin 2) :
    ((repairField i.castSucc).bicoloredSubgraph (repairPairs i).1 (repairPairs i).2).ConnectedComponent :=
  ((repairField i.castSucc).bicoloredSubgraph (repairPairs i).1 (repairPairs i).2).connectedComponentMk
    ⟨(repairChains i).head!,repair_root_active i⟩

theorem actual_repair_step (i : Fin 2) :
    repairField i.succ = (repairField i.castSucc).swapOnKempeComponent
      (repairPairs i).1 (repairPairs i).2 (repairComponent i) := by
  apply DFunLike.ext
  intro e
  rw [(repairField i.castSucc).swap_apply_of_chain _ _ (repairComponent i) (repairChains i)
    (repair_good i).1 (repair_good i).2.1 (repair_good i).2.2.1
    (repair_good i).2.2.2 ((repairField i.castSucc).mem_kempeComponentSet_self (repair_root_active i)) e]
  revert i e
  decide +kernel

theorem separate_repair_history : Relation.ReflTransGen exterior.KempeStep (field 0) (repairField 2) := by
  have first : exterior.KempeStep (repairField 0) (repairField 1) :=
    ⟨(repairPairs 0).1,(repairPairs 0).2,repairComponent 0,actual_repair_step 0⟩
  have second : exterior.KempeStep (repairField 1) (repairField 2) :=
    ⟨(repairPairs 1).1,(repairPairs 1).2,repairComponent 1,actual_repair_step 1⟩
  exact (Relation.ReflTransGen.single first).tail second

theorem separate_rim_witness :
    NewExtension (taitWord (repairField 2)) ![red, blue, red, purple, blue, red, blue, purple, purple] := by decide +kernel

theorem separate_literal_reconstruction : Nonempty (Col expanded (taitWord (repairField 2))) :=
  L0RimCoclosure.literal_rim separate_rim_witness

end
end Mettapedia.GraphTheory.FourColor.L0SourceParityReturnObstruction
