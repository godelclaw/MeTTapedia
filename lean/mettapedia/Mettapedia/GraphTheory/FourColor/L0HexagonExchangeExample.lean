import Mettapedia.GraphTheory.FourColor.L0BoundaryMotionObstruction
import Mettapedia.GraphTheory.FourColor.HexagonExcursionExchange
import Mettapedia.GraphTheory.FourColor.L0DefectMonotoneTrap

/-! # A hexagon exchange in the preserved native L₀ exterior

One closed hexagon switch shortens a marked boundary component from 34 to
16 edges. Two subsequent actual current component switches reconstruct the
literal larger rim. All steps retain their complete shared fields.

The incidence is the existing native 40/44 source. Its rotations and native
endpoint guards are independently replayed; this module kernel checks the
literal fields, maximal components, shortening and reconstruction.
No universal supply of this hexagon or fixed phase bound is asserted.
-/

namespace Mettapedia.GraphTheory.FourColor.L0HexagonExchangeExample

open L0DefectMonotoneTrap FullereneL0ColourContract IncidenceKempeSwitch
open GoertzelV24ForkInterfaceSupport GoertzelV24PortTangleGluing
open GoertzelV24PortTangleGluing.PortTangle

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def initialAssignment : Edge → Fin 3 := ![2, 0, 1, 1, 0, 0, 1, 2, 2, 0, 1, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 2, 1, 0, 2, 0, 2, 1, 1, 0, 1, 2, 0, 2, 0, 0, 2, 2, 1, 0, 2, 0, 1, 2, 0, 2, 1, 2, 1, 0, 1, 2, 1, 0, 1, 2, 0]
def initial : Field := colouring inc Finset.univ initialAssignment (by decide +kernel)

def afterHexChain : List Edge := [35, 36, 41, 47, 39, 37]
def afterHexAssignment (e : Edge) : Fin 3 :=
  if e ∈ afterHexChain then Equiv.swap 0 2 (initialAssignment e)
  else initialAssignment e
def afterHex : Field := colouring inc Finset.univ afterHexAssignment (by decide +kernel)
def afterHexComponent : (initial.bicoloredSubgraph 0 2).ConnectedComponent :=
  (initial.bicoloredSubgraph 0 2).connectedComponentMk ⟨35, Or.inl rfl⟩

theorem afterHex_is_actual : afterHex = initial.swapOnKempeComponent 0 2 afterHexComponent := by
  apply DFunLike.ext
  intro e
  rw [initial.swap_apply_of_chain 0 2 afterHexComponent afterHexChain
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel : (35 : Edge) ∈ afterHexChain)
    (initial.mem_kempeComponentSet_self (Or.inl rfl)) e]
  revert e
  decide +kernel

def afterPathChain : List Edge := [54, 34, 2, 1, 22, 23, 28, 29, 38, 37, 27, 15, 14, 16, 19, 56]
def afterPathAssignment (e : Edge) : Fin 3 :=
  if e ∈ afterPathChain then Equiv.swap 0 1 (afterHexAssignment e)
  else afterHexAssignment e
def afterPath : Field := colouring inc Finset.univ afterPathAssignment (by decide +kernel)
def afterPathComponent : (afterHex.bicoloredSubgraph 0 1).ConnectedComponent :=
  (afterHex.bicoloredSubgraph 0 1).connectedComponentMk ⟨54, Or.inr rfl⟩

theorem afterPath_is_actual : afterPath = afterHex.swapOnKempeComponent 0 1 afterPathComponent := by
  apply DFunLike.ext
  intro e
  rw [afterHex.swap_apply_of_chain 0 1 afterPathComponent afterPathChain
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel : (54 : Edge) ∈ afterPathChain)
    (afterHex.mem_kempeComponentSet_self (Or.inr rfl)) e]
  revert e
  decide +kernel

def finishedChain : List Edge := [54, 33, 4, 0, 2, 55]
def finishedAssignment (e : Edge) : Fin 3 :=
  if e ∈ finishedChain then Equiv.swap 0 2 (afterPathAssignment e)
  else afterPathAssignment e
def finished : Field := colouring inc Finset.univ finishedAssignment (by decide +kernel)
def finishedComponent : (afterPath.bicoloredSubgraph 0 2).ConnectedComponent :=
  (afterPath.bicoloredSubgraph 0 2).connectedComponentMk ⟨54, Or.inl rfl⟩

theorem finished_is_actual : finished = afterPath.swapOnKempeComponent 0 2 finishedComponent := by
  apply DFunLike.ext
  intro e
  rw [afterPath.swap_apply_of_chain 0 2 finishedComponent finishedChain
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel : (54 : Edge) ∈ finishedChain)
    (afterPath.mem_kempeComponentSet_self (Or.inl rfl)) e]
  revert e
  decide +kernel

theorem initial_word : word initial = L0BoundaryMotionObstruction.lockedWord := by decide +kernel
theorem initial_extends_path : OldExtension (word initial) ![blue,red,purple] := by decide +kernel
theorem hex_preserves_boundary : word afterHex = word initial := by decide +kernel
theorem path_leaves_old_domain : ∀ x : Fin 3 → Color, ¬ OldExtension (word afterPath) x := by
  decide +kernel

theorem physical_history :
    Relation.ReflTransGen (IncidenceKempeSwitch.graph inc Finset.univ).KempeStep initial finished := by
  have first : (IncidenceKempeSwitch.graph inc Finset.univ).KempeStep initial afterHex :=
    ⟨0,2,afterHexComponent,afterHex_is_actual⟩
  have second : (IncidenceKempeSwitch.graph inc Finset.univ).KempeStep afterHex afterPath :=
    ⟨0,1,afterPathComponent,afterPath_is_actual⟩
  have third : (IncidenceKempeSwitch.graph inc Finset.univ).KempeStep afterPath finished :=
    ⟨0,2,finishedComponent,finished_is_actual⟩
  exact ((Relation.ReflTransGen.single first).tail second).tail third

def oldMarked : (initial.bicoloredSubgraph 0 1).ConnectedComponent :=
  (initial.bicoloredSubgraph 0 1).connectedComponentMk ⟨54, Or.inr rfl⟩
def oldMarkedChain : List Edge := [54, 34, 2, 1, 22, 23, 28, 29, 38, 39, 48, 49, 50, 25, 3, 4, 30, 32, 42, 44, 46, 41, 10, 9, 20, 12, 13, 35, 27, 15, 14, 16, 19, 56]

theorem old_marked_members (e : Edge) :
    e ∈ initial.kempeComponentSet 0 1 oldMarked ↔ e ∈ oldMarkedChain :=
  initial.kempe_component_iff_mem_chain 0 1 oldMarked oldMarkedChain
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel : (54 : Edge) ∈ oldMarkedChain)
    (initial.mem_kempeComponentSet_self (Or.inr rfl)) e

theorem new_marked_members (e : Edge) :
    e ∈ afterHex.kempeComponentSet 0 1 afterPathComponent ↔ e ∈ afterPathChain :=
  afterHex.kempe_component_iff_mem_chain 0 1 afterPathComponent afterPathChain
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel : (54 : Edge) ∈ afterPathChain)
    (afterHex.mem_kempeComponentSet_self (Or.inr rfl)) e

theorem marked_path_lengths :
    (Finset.univ.filter fun e => e ∈ oldMarkedChain).card = 34 ∧
      (Finset.univ.filter fun e => e ∈ afterPathChain).card = 16 := by decide +kernel

/-- These are cardinalities of the actual maximal current components, not
just lengths of proposed paths. -/
theorem actual_component_sizes :
    (initial.kempeComponentSet 0 1 oldMarked).ncard = 34 ∧
      (afterHex.kempeComponentSet 0 1 afterPathComponent).ncard = 16 := by
  have oldSame : initial.kempeComponentSet 0 1 oldMarked =
      (oldMarkedChain.toFinset : Set Edge) := by
    ext e
    simpa using old_marked_members e
  have newSame : afterHex.kempeComponentSet 0 1 afterPathComponent =
      (afterPathChain.toFinset : Set Edge) := by
    ext e
    simpa using new_marked_members e
  rw [oldSame,newSame,Set.ncard_coe_finset,Set.ncard_coe_finset]
  decide +kernel

theorem terminal_extension : NewExtension (word finished)
    ![blue,red,purple,blue,red,blue,purple,red,purple] := by decide +kernel

theorem literal_rim_reconstruction : Nonempty (Col expanded (word finished)) :=
  L0RimCoclosure.literal_rim terminal_extension

end Mettapedia.GraphTheory.FourColor.L0HexagonExchangeExample
