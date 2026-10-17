import Mettapedia.GraphTheory.Kempe.SingleContactGrowth
import Mettapedia.GraphTheory.FourColor.IncidenceKempeSwitch

/-! # A single-contact exchange on the retained forty-vertex source

The edge incidence and the blue field are read from the preserved
`l0-red-closing-input.json` and its source. The two eight-edge cycles are
whole current components. The generic exchange strictly enlarges the
marked component and fixes every edge meeting the original path.
The native face and connectivity interpretation is program checked.
-/

namespace Mettapedia.GraphTheory.FourColor.L0SingleContactGrowthExample

open _root_.SimpleGraph SimpleGraph.Coloring IncidenceKempeSwitch
open GoertzelV24ForkInterfaceSupport
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

abbrev Vertex := Fin 40
abbrev Edge := Fin 60

def originalVertices : Vertex → Nat := ![5, 6, 9, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 51, 52, 53, 54, 55, 56, 57, 58, 59]
def inc : Edge → Finset Vertex := ![{0, 1}, {0, 13}, {0, 22}, {1, 15}, {1, 20}, {2, 4}, {2, 26}, {2, 34}, {3, 4}, {3, 10}, {3, 31}, {4, 24}, {5, 6}, {5, 9}, {5, 27}, {6, 7}, {6, 16}, {7, 8}, {7, 14}, {8, 9}, {8, 12}, {9, 10}, {10, 11}, {11, 12}, {11, 23}, {12, 13}, {13, 14}, {14, 18}, {15, 18}, {15, 39}, {16, 17}, {16, 28}, {17, 18}, {17, 30}, {19, 20}, {19, 26}, {19, 32}, {20, 21}, {21, 22}, {21, 25}, {22, 23}, {23, 24}, {24, 25}, {25, 26}, {27, 28}, {27, 31}, {28, 29}, {29, 30}, {29, 36}, {30, 38}, {31, 35}, {32, 33}, {32, 39}, {33, 34}, {33, 37}, {34, 35}, {35, 36}, {36, 37}, {37, 38}, {38, 39}]
def colours : Edge → Fin 3 := ![0, 2, 1, 1, 2, 2, 1, 0, 0, 1, 2, 1, 0, 1, 2, 1, 2, 2, 0, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 0, 1, 1, 2, 1, 0, 2, 0, 2, 1, 0, 2, 0, 2, 0, 1, 2, 0, 1, 1, 0, 0, 1, 2, 1, 1, 2, 0, 2, 0]
def oldChain : List Edge := [12, 13, 19, 20, 25, 26, 18, 15]
def crossChain : List Edge := [12, 14, 44, 46, 47, 33, 30, 16]
def neighbours : Edge → Edge × Edge := ![(2,3), (0,0), (0,40), (0,28), (0,0), (0,0), (7,35), (6,55), (9,11), (8,22), (0,0), (8,42), (13,15), (12,19), (0,0), (12,18), (0,0), (0,0), (15,26), (13,20), (19,25), (0,0), (9,24), (0,0), (22,40), (20,26), (18,25), (0,0), (3,32), (0,0), (31,32), (30,44), (28,30), (0,0), (35,37), (6,34), (0,0), (34,39), (0,0), (37,42), (2,24), (0,0), (11,39), (0,0), (31,45), (44,50), (0,0), (48,49), (47,57), (47,59), (45,55), (52,54), (51,59), (0,0), (51,57), (7,50), (0,0), (48,54), (0,0), (49,52)]
def contact : Edge := 12
def left : Edge := 13
def right : Edge := 15
def firstNew : Edge := 14
def secondNew : Edge := 16
def grownChain : List Edge := [13, 14, 45, 50, 55, 7, 6, 35, 34, 37, 39, 42, 11, 8, 9, 22, 24, 40, 2, 0, 3, 28, 32, 33, 49, 59, 52, 51, 54, 57, 48, 46, 31, 16, 15, 18, 26, 25, 20, 19]
def oldPath : Finset Vertex := {3, 4, 9, 10}

abbrev G := graph inc Finset.univ
private theorem proper_colours : Proper inc Finset.univ colours := by decide +kernel
def initial : G.Coloring (Fin 3) := colouring inc Finset.univ colours proper_colours

def X : (initial.bicoloredSubgraph 0 1).ConnectedComponent :=
  (initial.bicoloredSubgraph 0 1).connectedComponentMk ⟨contact,by change initial contact = 0 ∨ initial contact = _; decide +kernel⟩
def Y : (initial.bicoloredSubgraph 0 2).ConnectedComponent :=
  (initial.bicoloredSubgraph 0 2).connectedComponentMk ⟨contact,by change initial contact = 0 ∨ initial contact = _; decide +kernel⟩

theorem old_component (e : Edge) : e ∈ initial.kempeComponentSet 0 1 X ↔ e ∈ oldChain := by
  apply initial.kempe_component_iff_mem_chain 0 1 X oldChain (x := contact)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact initial.mem_kempeComponentSet_self _

theorem cross_component (e : Edge) : e ∈ initial.kempeComponentSet 0 2 Y ↔ e ∈ crossChain := by
  apply initial.kempe_component_iff_mem_chain 0 2 Y crossChain (x := contact)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact initial.mem_kempeComponentSet_self _

private theorem neighbour_check : ∀ e : Edge, (initial e = 0 ∨ initial e = 1) →
    (neighbours e).1 ≠ (neighbours e).2 ∧
    (initial (neighbours e).1 = 0 ∨ initial (neighbours e).1 = 1) ∧
    (initial (neighbours e).2 = 0 ∨ initial (neighbours e).2 = 1) ∧
    ∀ f : Edge, (initial f = 0 ∨ initial f = 1) →
      (G.Adj e f ↔ f = (neighbours e).1 ∨ f = (neighbours e).2) := by decide +kernel

theorem two_factor : (initial.bicoloredSubgraph 0 1).IsCycles := by
  intro e _
  obtain ⟨different,activeFirst,activeSecond,all⟩ := neighbour_check e.val e.property
  let first : initial.bicoloredSet 0 1 := ⟨(neighbours e.val).1,by
    change initial (neighbours e.val).1 = 0 ∨ initial (neighbours e.val).1 = 1
    exact activeFirst⟩
  let second : initial.bicoloredSet 0 1 := ⟨(neighbours e.val).2,by
    change initial (neighbours e.val).2 = 0 ∨ initial (neighbours e.val).2 = 1
    exact activeSecond⟩
  apply Set.ncard_eq_two.mpr
  refine ⟨first,second,fun same => different (congrArg Subtype.val same),?_⟩
  ext f
  constructor
  · intro edge
    rcases (all f.val f.property).mp edge with same | same
    · exact Or.inl (Subtype.ext same)
    · exact Or.inr (Subtype.ext same)
  · rintro (rfl | rfl)
    · exact (all first.val first.property).mpr (.inl rfl)
    · exact (all second.val second.property).mpr (.inr rfl)

theorem only_contact : ∀ e, e ∈ initial.kempeComponentSet 0 1 X →
    e ∈ initial.kempeComponentSet 0 2 Y → e = contact := by
  intro e first second
  have checked : ∀ e : Edge, e ∈ oldChain → e ∈ crossChain → e = contact := by decide +kernel
  exact checked e ((old_component e).mp first) ((cross_component e).mp second)

/-- The same actual full source is recoloured by one entire component;
all seven surviving old edges and two new ones lie in a strictly larger
current marked component. There is no search for a future colouring. -/
theorem strict_growth :
    ∃ Z : ((initial.swapOnKempeComponent 0 2 Y).bicoloredSubgraph 0 1).ConnectedComponent,
      (∀ e, e ∈ initial.kempeComponentSet 0 1 X → e ≠ contact →
        e ∈ (initial.swapOnKempeComponent 0 2 Y).kempeComponentSet 0 1 Z) ∧
      firstNew ∈ (initial.swapOnKempeComponent 0 2 Y).kempeComponentSet 0 1 Z ∧
      secondNew ∈ (initial.swapOnKempeComponent 0 2 Y).kempeComponentSet 0 1 Z ∧
      (initial.kempeComponentSet 0 1 X).toFinset.card <
        ((initial.swapOnKempeComponent 0 2 Y).kempeComponentSet 0 1 Z).toFinset.card := by
  apply initial.single_contact_cycle_grows 0 1 2 X Y two_factor
    (by decide) (by decide) contact left firstNew secondNew left right
  · exact (old_component contact).mpr (by decide +kernel)
  · exact (cross_component contact).mpr (by decide +kernel)
  · exact only_contact
  · exact (old_component left).mpr (by decide +kernel)
  · decide +kernel
  · exact (old_component left).mpr (by decide +kernel)
  · decide +kernel
  · exact (old_component right).mpr (by decide +kernel)
  · decide +kernel
  all_goals decide +kernel

/-- This particular source switch is disjoint from the literal old path,
including every edge crossing from that path into its exterior. -/
theorem old_path_fixed (e : Edge) (touches : ¬Disjoint (inc e) oldPath) :
    initial.swapOnKempeComponent 0 2 Y e = initial e := by
  apply initial.swapOnKempeComponent_apply_of_not_mem
  intro selected
  have checked : ∀ e : Edge, e ∈ crossChain → Disjoint (inc e) oldPath := by decide +kernel
  exact touches (checked e ((cross_component e).mp selected))

def grown := initial.swapOnKempeComponent 0 2 Y
def grownColour (e : Edge) : Fin 3 :=
  if e ∈ crossChain then Equiv.swap 0 2 (colours e) else colours e

theorem grown_read (e : Edge) : grown e = grownColour e := by
  by_cases selected : e ∈ initial.kempeComponentSet 0 2 Y
  · have member := (cross_component e).mp selected
    rw [show grown = initial.swapOnKempeComponent 0 2 Y from rfl,
      initial.swapOnKempeComponent_apply_of_mem selected]
    exact (ite_eq_left member).symm
  · have outside : e ∉ crossChain := fun h => selected ((cross_component e).mpr h)
    rw [show grown = initial.swapOnKempeComponent 0 2 Y from rfl,
      initial.swapOnKempeComponent_apply_of_not_mem selected]
    exact (ite_eq_right outside).symm

def Z : (grown.bicoloredSubgraph 0 1).ConnectedComponent :=
  (grown.bicoloredSubgraph 0 1).connectedComponentMk ⟨left,by
    change grown left = 0 ∨ grown left = 1
    rw [grown_read]
    decide +kernel⟩

theorem grown_component (e : Edge) : e ∈ grown.kempeComponentSet 0 1 Z ↔ e ∈ grownChain := by
  apply grown.kempe_component_iff_mem_chain 0 1 Z grownChain (x := left)
  · decide +kernel
  · intro x member
    rw [grown_read]
    have check : ∀ x : Edge, x ∈ grownChain → grownColour x = 0 ∨ grownColour x = 1 := by decide +kernel
    exact check x member
  · intro x member y adjacent active
    change grown y = 0 ∨ grown y = 1 at active
    rw [grown_read] at active
    have check : ∀ x y : Edge, x ∈ grownChain → G.Adj x y →
        (grownColour y = 0 ∨ grownColour y = 1) → y ∈ grownChain := by decide +kernel
    exact check x y member adjacent active
  · decide +kernel
  · exact grown.mem_kempeComponentSet_self _

/-- Both cardinalities refer to whole current components on the same
source incidence, before and after the single physical switch. -/
theorem exact_growth :
    (initial.kempeComponentSet 0 1 X).toFinset.card = 8 ∧
      (grown.kempeComponentSet 0 1 Z).toFinset.card = 40 := by
  have before : (initial.kempeComponentSet 0 1 X).toFinset = oldChain.toFinset := by
    ext e; simp [old_component]
  have after : (grown.kempeComponentSet 0 1 Z).toFinset = grownChain.toFinset := by
    ext e; simp [grown_component]
  rw [before,after]
  decide +kernel

end
end Mettapedia.GraphTheory.FourColor.L0SingleContactGrowthExample
