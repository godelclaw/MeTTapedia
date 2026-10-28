import MettapediaFourColor.FacialHoleRouting
import MettapediaFourColor.FacialHoleExamples

/-!
# Terminal-edge routing on straight and bent embedded strips

Both consumers admit every colouring of every prescribed core deletion.
Their independently checked facial peelings cover the entire core. The
route either finishes or ends at the stated edge; it never erases an
exterior vertex. Neither endpoint of the edge is selected in advance.

This reduces the routing support, not the number of graph darts. No
finishing theorem at either terminal edge is asserted.
-/

namespace FourColor.FacialHoleRoutingExamples

open Color SimpleGraph FacialHoleExchange FacialHoleExamples FacialHoleRouting
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation

set_option maxRecDepth 16384

def straight11Port (i : Fin 6) : {v : Fin 15 // v ≠ 11} :=
  ⟨(![10,12,7,8,0,9] : Fin 6 → Fin 15) i,by fin_cases i <;> decide +kernel⟩
def straight11 : Star straightRotation 6 where
  centre := 11
  port := straight11Port
  injective := by decide +kernel
  edge := by decide +kernel
  cover := by decide +kernel
  turn := by intro i; apply Dart.ext; fin_cases i <;> decide +kernel

def straightTarget : Finset (Fin 15) := {12,13}
def straightRegion : Finset (Fin 15) := {9,11,10,12,13}

def straightPeeling : Peeling straightRotation straightTarget straightRegion 3 :=
  .five (.six (.six .base straight6 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) straight11 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) straight5 (by decide +kernel)
    (by decide +kernel)

theorem straight_region : ∀ v, v ∈ straightRegion ↔ v ∈ straightCore := by
  decide +kernel
theorem straight_target_edge : straight.Adj 12 13 := by decide +kernel
theorem straight_card : straightRegion.card = straightTarget.card+3 :=
  straightPeeling.card

/-- One supplied peeling works for all five possible holes and all input
fields. The terminal set consists of one actual edge. -/
theorem straight_routes (hole : Fin 15) (mem : hole ∈ straightCore)
    (C : (FacialHoleExchange.Deleted straight hole).Coloring Color) :
    ∃ moves, moves ≤ 3 ∧ ∃ w : Witness straightTarget C moves,
      w.switches ≤ 4 ∧ ∀ v ∈ w.holes, v ∈ straightCore := by
  obtain ⟨m,bound,w,kept⟩ := straightPeeling.route straight_triangular
    straight_cyclic straight_connected straight_planar hole
    ((straight_region hole).mpr mem) C
  refine ⟨m,bound,w,Nat.le_trans w.switches_le (Nat.succ_le_succ bound),?_⟩
  exact fun v hv => (straight_region v).mp (kept v hv)

def bent13Port (i : Fin 6) : {v : Fin 17 // v ≠ 13} :=
  ⟨(![11,14,6,7,8,12] : Fin 6 → Fin 17) i,by fin_cases i <;> decide +kernel⟩
def bent13 : Star bentRotation 6 where
  centre := 13
  port := bent13Port
  injective := by decide +kernel
  edge := by decide +kernel
  cover := by decide +kernel
  turn := by intro i; apply Dart.ext; fin_cases i <;> decide +kernel

def bent12Port (i : Fin 6) : {v : Fin 17 // v ≠ 12} :=
  ⟨(![11,13,8,9,0,10] : Fin 6 → Fin 17) i,by fin_cases i <;> decide +kernel⟩
def bent12 : Star bentRotation 6 where
  centre := 12
  port := bent12Port
  injective := by decide +kernel
  edge := by decide +kernel
  cover := by decide +kernel
  turn := by intro i; apply Dart.ext; fin_cases i <;> decide +kernel

def bentTarget : Finset (Fin 17) := {14,15}
def bentRegion : Finset (Fin 17) := {10,12,13,11,14,15}

def bentPeeling : Peeling bentRotation bentTarget bentRegion 4 :=
  .five (.six (.six (.six .base bent6 (by decide +kernel)
        (by decide +kernel) (by decide +kernel)) bent13 (by decide +kernel)
        (by decide +kernel) (by decide +kernel)) bent12 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) bent5 (by decide +kernel)
    (by decide +kernel)

theorem bent_region : ∀ v, v ∈ bentRegion ↔ v ∈ bentCore := by decide +kernel
theorem bent_target_edge : bent.Adj 14 15 := by decide +kernel
theorem bent_card : bentRegion.card = bentTarget.card+4 := bentPeeling.card

/-- The bent core uses a different facial peeling and admits all six
deleted-vertex positions. Each exchange uses one whole prepared field. -/
theorem bent_routes (hole : Fin 17) (mem : hole ∈ bentCore)
    (C : (FacialHoleExchange.Deleted bent hole).Coloring Color) :
    ∃ moves, moves ≤ 4 ∧ ∃ w : Witness bentTarget C moves,
      w.switches ≤ 5 ∧ ∀ v ∈ w.holes, v ∈ bentCore := by
  obtain ⟨m,bound,w,kept⟩ := bentPeeling.route bent_triangular
    bent_cyclic bent_connected bent_planar hole ((bent_region hole).mpr mem) C
  refine ⟨m,bound,w,Nat.le_trans w.switches_le (Nat.succ_le_succ bound),?_⟩
  exact fun v hv => (bent_region v).mp (kept v hv)

end FourColor.FacialHoleRoutingExamples
