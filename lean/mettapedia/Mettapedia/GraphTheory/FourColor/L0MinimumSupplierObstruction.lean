import Mettapedia.GraphTheory.FourColor.L0HexagonSupplierObstruction
import Mettapedia.GraphTheory.FourColor.L0BoundaryNormalization

/-! # A genuine geometric minimum with no initial shortening hexagon

Reverse the same native four-vertex path. Its marked component is the old
red/purple component at port zero. It has five retained vertices, and no
proper field with the same complete boundary can have fewer. This lower
bound holds over all such fields, hence over every physical history fibre.

All two-pair-phase endpoints still miss Ready. Three actual component
switches still reconstruct the rim. Thus geometric minimality alone does
not repair the rejected initial-hexagon supplier. No permanent-class
obstruction or universal L₀ counterexample is asserted.
-/

namespace Mettapedia.GraphTheory.FourColor.L0MinimumSupplierObstruction

open L0HexagonSupplierObstruction FullereneL0ColourContract
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- Reversing the source path turns its six ordered ports halfway around. -/
def halfTurn (w : Word) : Word := fun p => w (p+3)

theorem halfTurn_twice (w : Word) : halfTurn (halfTurn w) = w := by
  funext p
  change w ((p+3)+3) = w p
  have arithmetic : ∀ p : Fin 6, (p+3)+3 = p := by decide +kernel
  rw [arithmetic]

def rimHalfTurn (x : Fin 9 → Color) : Fin 9 → Color :=
  fun e => x (![4,5,6,7,0,1,2,3,8] e)

theorem extension_halfTurn {w : Word} {x : Fin 9 → Color} (h : NewExtension w x) :
    NewExtension (halfTurn w) (rimHalfTurn x) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  exact ⟨h4,h5,h6,h7,h0,h1,h2,h3⟩

private theorem pattern_halfTurn : ∀ pair reversed kind,
    halfTurn (L0RimCoclosure.patternWord pair reversed kind) =
      L0RimCoclosure.patternWord pair (!reversed) (!kind) := by decide +kernel

private theorem ready_halfTurn {w : Word} (h : L0RimCoclosure.Ready w) :
    L0RimCoclosure.Ready (halfTurn w) := by
  rcases h with ⟨x,h⟩ | ⟨pair,reversed,kind,rfl⟩
  · exact Or.inl ⟨_,extension_halfTurn h⟩
  · exact Or.inr ⟨pair,!reversed,!kind,pattern_halfTurn pair reversed kind⟩

theorem halfTurn_ready_iff (w : Word) :
    L0RimCoclosure.Ready (halfTurn w) ↔ L0RimCoclosure.Ready w := by
  constructor
  · intro h
    simpa only [halfTurn_twice] using ready_halfTurn h
  · exact ready_halfTurn

theorem reversed_locked : L0BoundaryNormalization.Locked (halfTurn (word initial)) := by
  decide +kernel

theorem reversed_extends_path : OldExtension (halfTurn (word initial)) ![purple,red,blue] := by
  decide +kernel

theorem reversed_no_two_phases (D E : Field) (a b r s : Fin 3)
    (firstPhase : Relation.ReflTransGen (SimpleGraph.KempePairHistory.Step a b) initial D)
    (secondPhase : Relation.ReflTransGen (SimpleGraph.KempePairHistory.Step r s) D E) :
    ¬ L0RimCoclosure.Ready (halfTurn (word E)) :=
  fun h => no_two_phases D E a b r s firstPhase secondPhase ((halfTurn_ready_iff _).mp h)

theorem reversed_literal_rim : Nonempty (Col expanded (halfTurn (word after3))) :=
  L0RimCoclosure.literal_rim (extension_halfTurn terminal_extension)

/-- The complete fixed boundary, including all original port identities. -/
def FixedBoundary (C : Field) : Prop := ∀ p, C (port p) = initial (port p)

theorem fixedBoundary_iff_word (C : Field) : FixedBoundary C ↔ word C = word initial := by
  have injective : Function.Injective colour := by decide +kernel
  constructor
  · intro h
    exact funext fun p => congrArg colour (h p)
  · intro h p
    exact injective (congrFun h p)

theorem fixedBoundary_iff_reversed_word (C : Field) :
    FixedBoundary C ↔ halfTurn (word C) = halfTurn (word initial) := by
  rw [fixedBoundary_iff_word]
  constructor
  · exact congrArg halfTurn
  · intro h
    simpa only [halfTurn_twice] using congrArg halfTurn h

private theorem boundary_zero (C : Field) (fixed : FixedBoundary C) : C 51 = 2 := fixed 0

def markedComponent (C : Field) (fixed : FixedBoundary C) :
    (C.bicoloredSubgraph 0 2).ConnectedComponent :=
  (C.bicoloredSubgraph 0 2).connectedComponentMk ⟨51,Or.inr (boundary_zero C fixed)⟩

/-- Actual retained vertices touched by the marked physical component.
Port edges contribute their retained endpoint only. -/
def markedVertices (C : Field) (fixed : FixedBoundary C) : Set Vertex :=
  {v | ∃ e, e ∈ C.kempeComponentSet 0 2 (markedComponent C fixed) ∧ v ∈ inc e}

private theorem next_colour (C : Field) (incoming left right : Edge) (target : Fin 3)
    (h1 : exterior.Adj incoming left) (h2 : exterior.Adj incoming right)
    (h3 : exterior.Adj left right) (different : C incoming ≠ target) :
    C left = target ∨ C right = target := by
  have palette : ∀ a b c q : Fin 3, a ≠ b → a ≠ c → b ≠ c → a = q ∨ b = q ∨ c = q := by
    decide +kernel
  exact (palette _ _ _ target (C.valid h1) (C.valid h2) (C.valid h3)).resolve_left different

private def paths : Fin 12 → Fin 4 → Edge :=
  ![![32,15,14,13],![32,15,14,16],![32,31,2,0],![32,31,2,1],
    ![32,31,29,28],![32,31,29,30],![33,30,28,4],![33,30,28,25],
    ![33,30,29,2],![33,30,29,31],![33,34,26,25],![33,34,26,27]]

private def GoodPath (C : Field) (i : Fin 12) : Prop :=
  C (paths i 0) = 0 ∧ C (paths i 1) = 2 ∧ C (paths i 2) = 0 ∧ C (paths i 3) = 2

/-- Properness and the fixed port colours force four internal steps. Only
twelve local uncoloured paths are used; no complete field is enumerated. -/
private theorem good_path_exists (C : Field) (fixed : FixedBoundary C) : ∃ i, GoodPath C i := by
  have h51 : C 51 = 2 := fixed 0
  have h52 : C 52 = 1 := fixed 1
  have h56 : C 56 = 0 := fixed 5
  obtain h32 | h33 := next_colour C 51 32 33 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [h51]; decide +kernel)
  · obtain h15 | h31 := next_colour C 32 15 31 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [h32]; decide +kernel)
    · have h14 : C 14 = 0 := by
        obtain h | bad := next_colour C 15 14 52 0
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [h15]; decide +kernel)
        · exact h
        · rw [h52] at bad
          contradiction
      obtain h13 | h16 := next_colour C 14 13 16 2
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [h14]; decide +kernel)
      · exact ⟨0,h32,h15,h14,h13⟩
      · exact ⟨1,h32,h15,h14,h16⟩
    · obtain h2 | h29 := next_colour C 31 2 29 0
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [h31]; decide +kernel)
      · obtain h0 | h1 := next_colour C 2 0 1 2
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [h2]; decide +kernel)
        · exact ⟨2,h32,h31,h2,h0⟩
        · exact ⟨3,h32,h31,h2,h1⟩
      · obtain h28 | h30 := next_colour C 29 28 30 2
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [h29]; decide +kernel)
        · exact ⟨4,h32,h31,h29,h28⟩
        · exact ⟨5,h32,h31,h29,h30⟩
  · obtain h30 | h34 := next_colour C 33 30 34 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [h33]; decide +kernel)
    · obtain h28 | h29 := next_colour C 30 28 29 0
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [h30]; decide +kernel)
      · obtain h4 | h25 := next_colour C 28 4 25 2
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [h28]; decide +kernel)
        · exact ⟨6,h33,h30,h28,h4⟩
        · exact ⟨7,h33,h30,h28,h25⟩
      · obtain h2 | h31 := next_colour C 29 2 31 2
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [h29]; decide +kernel)
        · exact ⟨8,h33,h30,h29,h2⟩
        · exact ⟨9,h33,h30,h29,h31⟩
    · have h26 : C 26 = 0 := by
        obtain bad | h := next_colour C 34 5 26 0
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [h34]; decide +kernel)
        · exact False.elim ((C.valid (by decide +kernel : exterior.Adj 5 56)) (bad.trans h56.symm))
        · exact h
      obtain h25 | h27 := next_colour C 26 25 27 2
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [h26]; decide +kernel)
      · exact ⟨10,h33,h34,h26,h25⟩
      · exact ⟨11,h33,h34,h26,h27⟩

private def pathVertices (i : Fin 12) : Finset Vertex :=
  inc 51 ∪ inc (paths i 0) ∪ inc (paths i 1) ∪ inc (paths i 2) ∪ inc (paths i 3)

private theorem path_geometry : ∀ i,
    exterior.Adj 51 (paths i 0) ∧ exterior.Adj (paths i 0) (paths i 1) ∧
    exterior.Adj (paths i 1) (paths i 2) ∧ exterior.Adj (paths i 2) (paths i 3) ∧
    (pathVertices i).card = 5 := by decide +kernel

/-- This is a lower bound for every proper field with the original ordered
boundary, without a reachability or successful-choice assumption. -/
theorem retained_vertex_lower_bound (C : Field) (fixed : FixedBoundary C) :
    5 ≤ (markedVertices C fixed).ncard := by
  obtain ⟨i,h0,h1,h2,h3⟩ := good_path_exists C fixed
  obtain ⟨a0,a1,a2,a3,card⟩ := path_geometry i
  have root : (51 : Edge) ∈ C.kempeComponentSet 0 2 (markedComponent C fixed) :=
    C.mem_kempeComponentSet_self (Or.inr (boundary_zero C fixed))
  have m0 := C.mem_kempeComponentSet_of_adj root a0 (Or.inl h0)
  have m1 := C.mem_kempeComponentSet_of_adj m0 a1 (Or.inr h1)
  have m2 := C.mem_kempeComponentSet_of_adj m1 a2 (Or.inl h2)
  have m3 := C.mem_kempeComponentSet_of_adj m2 a3 (Or.inr h3)
  have subset : (pathVertices i : Set Vertex) ⊆ markedVertices C fixed := by
    intro v hv
    simp only [pathVertices,Finset.mem_coe,Finset.mem_union] at hv
    rcases hv with (((hv | hv) | hv) | hv) | hv
    · exact ⟨51,root,hv⟩
    · exact ⟨paths i 0,m0,hv⟩
    · exact ⟨paths i 1,m1,hv⟩
    · exact ⟨paths i 2,m2,hv⟩
    · exact ⟨paths i 3,m3,hv⟩
  calc
    5 = (pathVertices i : Set Vertex).ncard := by rw [Set.ncard_coe_finset,card]
    _ ≤ (markedVertices C fixed).ncard := Set.ncard_le_ncard subset

private theorem initial_members (e : Edge) :
    e ∈ initial.kempeComponentSet 0 2 (markedComponent initial (fun _ => rfl)) ↔
      e ∈ ([51,32,15,14,13,53] : List Edge) :=
  initial.kempe_component_iff_mem_chain 0 2 _ [51,32,15,14,13,53]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel : (51 : Edge) ∈ ([51,32,15,14,13,53] : List Edge))
    (initial.mem_kempeComponentSet_self (Or.inr rfl)) e

theorem initial_retained_vertices :
    markedVertices initial (fun _ => rfl) = ({6,7,8,19,20} : Finset Vertex) := by
  ext v
  change (∃ e, e ∈ initial.kempeComponentSet 0 2 (markedComponent initial (fun _ => rfl)) ∧
    v ∈ inc e) ↔ v ∈ ({6,7,8,19,20} : Finset Vertex)
  simp_rw [initial_members]
  revert v
  decide +kernel

theorem initial_size : (markedVertices initial (fun _ => rfl)).ncard = 5 := by
  rw [initial_retained_vertices,Set.ncard_coe_finset]
  decide +kernel

/-- The displayed input attains an absolute geometric minimum over all
proper fixed-boundary fields, hence also over its physical history fibre. -/
theorem initial_globally_minimal (C : Field) (fixed : FixedBoundary C) :
    (markedVertices initial (fun _ => rfl)).ncard ≤ (markedVertices C fixed).ncard := by
  rw [initial_size]
  exact retained_vertex_lower_bound C fixed

end Mettapedia.GraphTheory.FourColor.L0MinimumSupplierObstruction
