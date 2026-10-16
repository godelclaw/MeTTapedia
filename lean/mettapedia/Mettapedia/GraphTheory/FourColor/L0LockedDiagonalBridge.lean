import Mettapedia.GraphTheory.FourColor.L0PathPreservationObstruction

/-! # A locked opposite diagonal is compatible with the literal L0 repair

The preserved dodecahedral example has a twelve-vertex facial dual. Deleting
the middle path diagonal gives the a-graph of Tilley, arXiv:1511.06872v7,
Figure 6.1. Its designated opposite pair is (1,4) in the present numbering.

This module checks the two complete dual potentials against the SAME
exterior fields used by the actual component repair. Both potentials are
proper on the a-graph and keep the opposite pair equal. The repaired one
instead identifies the middle diagonal (0,3), and its ports colour the
larger L0 rim. Thus the opposite-pair equality is compatible with finishing.

The identification with the embedded dual, native rotations, and the
six-state a-graph Kempe class are independently replayed. No all-history
classification or general successful-choice supply is asserted here.
-/

namespace Mettapedia.GraphTheory.FourColor.L0LockedDiagonalBridge

open FullereneL0ColourContract
open L0PathPreservationObstruction (Edge initial repaired exterior taitWord rim)

noncomputable section
set_option autoImplicit false

def ends : Edge → Fin 12 × Fin 12 :=
  ![(4,5),(0,5),(4,6),(5,6),(6,7),(3,8),(7,8),(1,8),(1,9),
    (8,9),(2,9),(9,10),(2,10),(9,11),(10,11),(8,11),(7,11),
    (6,11),(6,10),(5,10),(2,5),(0,2),(0,4),(4,7),(3,7),(1,3),(1,2)]

def aEdges : Finset (Fin 12 × Fin 12) :=
  Finset.univ.image ends ∪ {(0,1),(3,4)}

def potential (after : Bool) : Fin 12 → Color :=
  if after then ![0,purple,red,0,purple,blue,red,blue,red,blue,purple,0]
  else ![0,red,purple,blue,red,blue,purple,0,purple,0,red,blue]

def decode (a : Fin 3) : Color := ![red,blue,purple] a

/-- Each literal exterior edge retains its actual two facial endpoints. -/
theorem initial_gradient (e : Edge) :
    potential false (ends e).1 + potential false (ends e).2 = decode (initial e) := by
  revert e
  decide +kernel

/-- The second potential observes the actual switched field, not another
colouring having the same boundary word. -/
theorem repaired_gradient (e : Edge) :
    potential true (ends e).1 + potential true (ends e).2 = decode (repaired e) := by
  rw [L0PathPreservationObstruction.repair_read]
  revert e
  decide +kernel

theorem proper_a_graph : ∀ after p, p ∈ aEdges →
    potential after p.1 ≠ potential after p.2 := by decide +kernel

theorem opposite_pair_equal :
    potential false 1 = potential false 4 ∧
      potential true 1 = potential true 4 := by decide +kernel

theorem middle_diagonal_changes :
    potential false 0 ≠ potential false 3 ∧
      potential true 0 = potential true 3 := by decide +kernel

/-- A literal larger-rim repair need not destroy this opposite-pair lock.
The two potentials read the very same actual before/after fields. -/
theorem repair_retains_opposite_pair :
    (∀ e, potential false (ends e).1 + potential false (ends e).2 = decode (initial e)) ∧
    (∀ e, potential true (ends e).1 + potential true (ends e).2 = decode (repaired e)) ∧
    (∀ after p, p ∈ aEdges → potential after p.1 ≠ potential after p.2) ∧
    (potential false 1 = potential false 4 ∧ potential true 1 = potential true 4) ∧
    exterior.KempeStep initial repaired ∧ NewExtension (taitWord repaired) rim :=
  ⟨initial_gradient,repaired_gradient,proper_a_graph,opposite_pair_equal,
    L0PathPreservationObstruction.actual_repair.1,
    L0PathPreservationObstruction.actual_repair.2.2⟩

end
end Mettapedia.GraphTheory.FourColor.L0LockedDiagonalBridge
