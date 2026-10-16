import Mettapedia.GraphTheory.FourColor.L0DefectMonotoneTrap
import Mettapedia.GraphTheory.FourColor.L0CanonicalSourceField

/-! # Two selected cross-connections can persist across a pentagon overlap

The preserved native incidence supplies a proper canonical source field
with all three initial port matchings. Switching the marked red/blue
component leaves the marked blue/purple port pair intact; switching the
marked blue/purple component leaves the marked red/blue port pair intact.
A subsequent red/purple switch after the first branch reconstructs the rim.

The source rotations and one-pentagon pocket intersection are independently
replayed. This module checks the exact incidence colouring, maximal current
components, the two persistent port pairs and the literal repair. It refutes
forced change of these two selected connections, not unrestricted L₀ repair
or a permanently blocked class.
-/

namespace Mettapedia.GraphTheory.FourColor.L0TwoCurveExchangeObstruction

open L0DefectMonotoneTrap FullereneL0ColourContract IncidenceKempeSwitch
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

abbrev exterior := graph inc Finset.univ

instance : DecidableRel exterior.Adj := by
  unfold exterior graph
  infer_instance

def port (p : Fin 6) : Edge := ⟨51+p.val,by omega⟩

def initialAssignment : Edge → Fin 3 := ![0, 2, 1, 2, 1, 1, 0, 2, 0, 2, 1, 0, 2, 1, 2, 1, 0, 1, 1, 2, 0, 1, 0, 2, 1, 0, 2, 0, 0, 1, 2, 1, 0, 0, 2, 2, 0, 1, 2, 0, 0, 2, 2, 1, 1, 0, 0, 1, 2, 1, 2, 1, 2, 2, 1, 0, 0]
def initial : Field := colouring inc Finset.univ initialAssignment (by decide +kernel)

def pair : Fin 3 → Fin 3 × Fin 3 := ![(0,1),(0,2),(1,2)]
def starts : Fin 3 → Fin 2 → Fin 6 := ![![0,3],![1,2],![0,2]]
def ends : Fin 3 → Fin 2 → Fin 6 := ![![5,4],![5,4],![1,3]]
def initialChains : Fin 3 → Fin 2 → List Edge := ![![[51, 20, 18, 16, 17, 22, 21, 56], [54, 33, 4, 0, 2, 55]], ![[52, 8, 9, 20, 12, 11, 14, 16, 19, 56], [53, 6, 7, 46, 41, 36, 35, 27, 26, 28, 23, 22, 1, 0, 3, 25, 50, 40, 38, 39, 48, 45, 42, 32, 30, 33, 34, 55]], ![[51, 9, 10, 41, 47, 48, 49, 50, 43, 42, 44, 7, 5, 52], [53, 31, 30, 4, 3, 24, 23, 17, 14, 15, 26, 29, 38, 37, 35, 13, 12, 18, 19, 21, 1, 2, 34, 54]]]

private theorem root_active : ∀ j k,
    initial (port (starts j k)) = (pair j).1 ∨
      initial (port (starts j k)) = (pair j).2 := by decide +kernel

def initialComponent (j : Fin 3) (k : Fin 2) :
    (initial.bicoloredSubgraph (pair j).1 (pair j).2).ConnectedComponent :=
  (initial.bicoloredSubgraph (pair j).1 (pair j).2).connectedComponentMk
    ⟨port (starts j k),root_active j k⟩

set_option synthInstance.maxSize 2048 in
private theorem chains_good : ∀ j k,
    (initialChains j k).IsChain exterior.Adj ∧
    (∀ e ∈ initialChains j k, initial e = (pair j).1 ∨ initial e = (pair j).2) ∧
    (∀ e ∈ initialChains j k, ∀ z, exterior.Adj e z →
      initial z = (pair j).1 ∨ initial z = (pair j).2 → z ∈ initialChains j k) ∧
    port (starts j k) ∈ initialChains j k := by decide +kernel

/-- Every listed path is its actual whole current component. Unlisted
closed components are not identified with boundary paths. -/
theorem initial_members (j : Fin 3) (k : Fin 2) (e : Edge) :
    e ∈ initial.kempeComponentSet (pair j).1 (pair j).2 (initialComponent j k) ↔
      e ∈ initialChains j k :=
  initial.kempe_component_iff_mem_chain _ _ (initialComponent j k) (initialChains j k)
    (chains_good j k).1 (chains_good j k).2.1 (chains_good j k).2.2.1
    (chains_good j k).2.2.2
    (initial.mem_kempeComponentSet_self (root_active j k)) e

/-- The three initial matchings are observed in this one proper field. -/
theorem initial_joint_ports (j : Fin 3) (k : Fin 2) (p : Fin 6) :
    port p ∈ initial.kempeComponentSet (pair j).1 (pair j).2 (initialComponent j k) ↔
      p = starts j k ∨ p = ends j k := by
  rw [initial_members]
  revert j k p
  decide +kernel

def afterXAssignment (e : Edge) : Fin 3 :=
  if e ∈ initialChains 0 0 then Equiv.swap 0 1 (initialAssignment e) else initialAssignment e
def afterX : Field := colouring inc Finset.univ afterXAssignment (by decide +kernel)

def afterYAssignment (e : Edge) : Fin 3 :=
  if e ∈ initialChains 2 1 then Equiv.swap 1 2 (initialAssignment e) else initialAssignment e
def afterY : Field := colouring inc Finset.univ afterYAssignment (by decide +kernel)

theorem afterX_actual : afterX = initial.swapOnKempeComponent 0 1 (initialComponent 0 0) := by
  apply DFunLike.ext
  intro e
  rw [initial.swap_apply_of_chain 0 1 (initialComponent 0 0) (initialChains 0 0)
    (chains_good 0 0).1 (chains_good 0 0).2.1 (chains_good 0 0).2.2.1
    (chains_good 0 0).2.2.2 (initial.mem_kempeComponentSet_self (root_active 0 0)) e]
  revert e
  decide +kernel

theorem afterY_actual : afterY = initial.swapOnKempeComponent 1 2 (initialComponent 2 1) := by
  apply DFunLike.ext
  intro e
  rw [initial.swap_apply_of_chain 1 2 (initialComponent 2 1) (initialChains 2 1)
    (chains_good 2 1).1 (chains_good 2 1).2.1 (chains_good 2 1).2.2.1
    (chains_good 2 1).2.2.2 (initial.mem_kempeComponentSet_self (root_active 2 1)) e]
  revert e
  decide +kernel

def afterXOtherChain : List Edge := [53, 31, 30, 4, 3, 24, 23, 22, 1, 2, 34, 54]
def afterXOther : (afterX.bicoloredSubgraph 1 2).ConnectedComponent :=
  (afterX.bicoloredSubgraph 1 2).connectedComponentMk ⟨53,Or.inr rfl⟩

def afterYOtherChain : List Edge := [51, 20, 12, 11, 14, 16, 19, 56]
def afterYOther : (afterY.bicoloredSubgraph 0 1).ConnectedComponent :=
  (afterY.bicoloredSubgraph 0 1).connectedComponentMk ⟨51,Or.inr rfl⟩

theorem afterX_other_members (e : Edge) :
    e ∈ afterX.kempeComponentSet 1 2 afterXOther ↔ e ∈ afterXOtherChain :=
  afterX.kempe_component_iff_mem_chain 1 2 afterXOther afterXOtherChain
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel : (53 : Edge) ∈ afterXOtherChain)
    (afterX.mem_kempeComponentSet_self (Or.inr rfl)) e

theorem afterY_other_members (e : Edge) :
    e ∈ afterY.kempeComponentSet 0 1 afterYOther ↔ e ∈ afterYOtherChain :=
  afterY.kempe_component_iff_mem_chain 0 1 afterYOther afterYOtherChain
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel : (51 : Edge) ∈ afterYOtherChain)
    (afterY.mem_kempeComponentSet_self (Or.inr rfl)) e

/-- Both selected cross-pair port connections persist. Their complete
components have been recomputed in their respective switched fields. -/
theorem both_cross_connections_persist :
    (∀ p : Fin 6, port p ∈ afterX.kempeComponentSet 1 2 afterXOther ↔ p = 2 ∨ p = 3) ∧
    (∀ p : Fin 6, port p ∈ afterY.kempeComponentSet 0 1 afterYOther ↔ p = 0 ∨ p = 5) := by
  constructor
  · intro p
    rw [afterX_other_members]
    revert p
    decide +kernel
  · intro p
    rw [afterY_other_members]
    revert p
    decide +kernel

def repairChain : List Edge := [51, 9, 8, 52]

def finishedAssignment (e : Edge) : Fin 3 :=
  if e ∈ repairChain then Equiv.swap 0 2 (afterXAssignment e) else afterXAssignment e
def finished : Field := colouring inc Finset.univ finishedAssignment (by decide +kernel)
def repairComponent : (afterX.bicoloredSubgraph 0 2).ConnectedComponent :=
  (afterX.bicoloredSubgraph 0 2).connectedComponentMk ⟨51,Or.inl rfl⟩

theorem finished_actual : finished = afterX.swapOnKempeComponent 0 2 repairComponent := by
  apply DFunLike.ext
  intro e
  rw [afterX.swap_apply_of_chain 0 2 repairComponent repairChain
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel : (51 : Edge) ∈ repairChain)
    (afterX.mem_kempeComponentSet_self (Or.inl rfl)) e]
  revert e
  decide +kernel

theorem initial_word : word initial = L0CanonicalObstruction.exteriorWord false := by decide +kernel

theorem initial_extends_path : OldExtension (word initial) ![purple,blue,red] := by
  rw [initial_word]
  exact L0CanonicalSourceField.first_profile_extends_path

theorem initial_not_ready : ¬ L0RimCoclosure.Ready (word initial) := by
  rw [initial_word]
  exact L0CanonicalSourceField.first_profile_not_ready

theorem physical_repair : Relation.ReflTransGen exterior.KempeStep initial finished := by
  have first : exterior.KempeStep initial afterX := ⟨0,1,initialComponent 0 0,afterX_actual⟩
  have second : exterior.KempeStep afterX finished := ⟨0,2,repairComponent,finished_actual⟩
  exact (Relation.ReflTransGen.single first).tail second

theorem terminal_extension : NewExtension (word finished) ![blue, purple, blue, red, purple, blue, purple, red, red] := by decide +kernel

theorem literal_rim_reconstruction : Nonempty (Col expanded (word finished)) :=
  L0RimCoclosure.literal_rim terminal_extension

end Mettapedia.GraphTheory.FourColor.L0TwoCurveExchangeObstruction
