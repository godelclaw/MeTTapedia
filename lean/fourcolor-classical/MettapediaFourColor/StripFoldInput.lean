import MettapediaFourColor.StripPartialColouring
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# A literal smaller input for the three-five strip

The connected path on core vertices 0, 1 and 4 is folded to one vertex.
Its quotient has seventeen vertices. Every quotient colouring reads back
to the actual source with only core vertex 1 omitted, keeping both split
ends at the same colour. A repeated colour among its other neighbours
allows direct restoration. The remaining four-colour case still needs
compatible preparation; ambient planarity and occurrence supply are
separate obligations.
-/

namespace FourColor.StripFoldInput

open SimpleGraph Color TriangleStripAnchors StripResponseSummary
open StripSourceExtension StripPartialColouring

def fold : Fin 19 → Fin 17 :=
  ![0,1,2,3,4,5,6,7,8,9,10,11,11,12,13,11,14,15,16]

def reduced : SimpleGraph (Fin 17) := input0099.graph.map fold

instance : DecidableRel reduced.Adj := by
  intro u v
  change Decidable (u ≠ v ∧ ∃ a b : Fin 19,
    input0099.graph.Adj a b ∧ fold a = u ∧ fold b = v)
  infer_instance

def omitted : Finset (Fin 8) := {1}
abbrev Partial := input0099.graph.induce {v | Live omitted v}

/-- Every collapsed source edge touches the omitted middle vertex. -/
theorem uncollapsed : ∀ u v : Fin 19, u ≠ 12 → v ≠ 12 →
    input0099.graph.Adj u v → fold u ≠ fold v := by decide +kernel

theorem live_ne_middle (v : Fin 19) (live : Live omitted v) : v ≠ 12 := by
  intro same
  subst v
  have no : ¬ Live omitted (vertex0099 1) := by
    rw [live_core]
    simp [omitted]
  exact no live

/-- The quotient colours every retained source vertex with its actual
original identifier. There is no supplied favourable boundary assignment. -/
def readback (C : reduced.Coloring Color) : Partial.Coloring Color :=
  .mk (fun v => C (fold v.val)) (fun {u v} edge =>
    C.valid (SimpleGraph.map_adj_apply' edge
      (uncollapsed u.val v.val (live_ne_middle _ u.property)
        (live_ne_middle _ v.property) edge)))

def boundary (C : reduced.Coloring Color) : Boundary := fun i => C (fold (port i))
def retained (C : reduced.Coloring Color) : Fin 8 → Color := fun v => C (fold (vertex0099 v))

theorem readback_boundary (C : reduced.Coloring Color) (i : Fin 11) :
    readback C ⟨port i,live_port omitted i⟩ = boundary C i := rfl

theorem partial_valid (C : reduced.Coloring Color) :
    ValidExcept (boundary C) omitted (retained C) := by
  constructor
  · intro v hv i hi
    have live : Live omitted (vertex0099 v) := (live_core omitted v).mpr hv
    exact C.valid (SimpleGraph.map_adj_apply'
      ((attachments_complete v i).mpr hi)
      (uncollapsed _ _ (live_ne_middle _ live)
        (live_ne_middle _ (live_port omitted i)) ((attachments_complete v i).mpr hi)))
  · intro e he hu hv
    have edge := (edges_complete e.1 e.2).mpr (Or.inl he)
    exact C.valid (SimpleGraph.map_adj_apply' edge
      (uncollapsed _ _ (live_ne_middle _ ((live_core omitted e.1).mpr hu))
        (live_ne_middle _ ((live_core omitted e.2).mpr hv)) edge))

theorem boundary_proper (C : reduced.Coloring Color) : ProperBoundary (boundary C) := by
  intro i j edge
  exact C.valid (SimpleGraph.map_adj_apply' edge
    (uncollapsed _ _ (live_ne_middle _ (live_port omitted i))
      (live_ne_middle _ (live_port omitted j)) edge))

/-- Splitting the fold retains one shared endpoint colour. -/
theorem shared_colour (C : reduced.Coloring Color) : retained C 0 = retained C 4 := rfl

theorem strict_size : Fintype.card (Fin 17) + 2 = Fintype.card (Fin 19) := by decide +kernel

def Released (C : reduced.Coloring Color) : Prop :=
  boundary C 8 = retained C 2 ∨ boundary C 8 = retained C 3

def missingColour (C : reduced.Coloring Color) : Color :=
  avoid (retained C 0) (retained C 2) (retained C 3)

def filled (C : reduced.Coloring Color) (v : Fin 8) : Color :=
  if v = 1 then missingColour C else retained C v

theorem neighbour_apart (C : reduced.Coloring Color) (v : Fin 8)
    (edge : (1,v) ∈ edges ∨ (v,1) ∈ edges) : missingColour C ≠ retained C v := by
  have apart := avoid_spec (retained C 0) (retained C 2) (retained C 3)
  fin_cases v <;> simp_all [edges,missingColour,retained,fold,vertex0099]

/-- The released case reconstructs a full source colouring using the same
quotient boundary and all seven retained colours. -/
theorem filled_valid (C : reduced.Coloring Color) (released : Released C) :
    ValidCore (boundary C) (filled C) := by
  have old := partial_valid C
  have apart := avoid_spec (retained C 0) (retained C 2) (retained C 3)
  constructor
  · intro v
    by_cases middle : v = 1
    · subst v
      have free : missingColour C ≠ boundary C 8 := by
        rcases released with same | same
        · exact same ▸ apart.2.1
        · exact same ▸ apart.2.2
      simpa [filled,unary,attachments] using free
    · simpa only [filled,ite_eq_right middle] using old.1 v (by simpa [omitted] using middle)
  · intro e he
    have ne : e.1 ≠ e.2 :=
      (by decide +kernel : ∀ e ∈ edges, e.1 ≠ e.2) e he
    by_cases left : e.1 = 1
    · have right : e.2 ≠ 1 := fun same => ne (left.trans same.symm)
      simp only [filled,ite_eq_left left,ite_eq_right right]
      exact neighbour_apart C e.2 (Or.inl (left ▸ he))
    · by_cases right : e.2 = 1
      · simp only [filled,ite_eq_right left,ite_eq_left right]
        exact (neighbour_apart C e.1 (Or.inr (right ▸ he))).symm
      · simp only [filled,ite_eq_right left,ite_eq_right right]
        exact old.2 e he (by simpa [omitted] using left) (by simpa [omitted] using right)

def restore (C : reduced.Coloring Color) (released : Released C) :
    input0099.graph.Coloring Color :=
  colouring (boundary C) (filled C) (boundary_proper C) (filled_valid C released)

theorem restore_boundary (C : reduced.Coloring Color) (released : Released C) (i : Fin 11) :
    restore C released (port i) = boundary C i := colour_port _ _ _

end FourColor.StripFoldInput
