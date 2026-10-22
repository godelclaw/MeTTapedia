import MettapediaFourColor.CoupledCapTemplates
import MettapediaFourColor.CappedAnnulusSphere

/-!
# A second diagonal exchange with unchanged boundary geometry

Starting from the exchanged coupled cap, remove edge 3--10 and insert
edge 9--11. The boundary and all annular attachments stay fixed. The new
triangle 9--10--11 will obstruct a particular two-colour boundary field.
Certification here concerns geometry alone.
-/

namespace FourColor.TwoChordCap

open SimpleGraph AnnularCapData
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

abbrev Cap := Fin 28

private def memberDecision {α : Type*} [DecidableEq α] (x : α) :
    (xs : List α) → Decidable (x ∈ xs)
  | [] => .isFalse (by simp)
  | y :: ys => by
    letI := memberDecision x ys
    exact decidable_of_iff (x = y ∨ x ∈ ys) List.mem_cons.symm
local instance {α : Type*} [DecidableEq α] (x : α) (xs : List α) : Decidable (x ∈ xs) :=
  memberDecision x xs

def adjacent (u v : Cap) : Prop :=
  (CoupledCapTemplates.exchangedGraph.Adj u v ∧
    ¬ ((u = 3 ∧ v = 10) ∨ (u = 10 ∧ v = 3))) ∨
  (u = 9 ∧ v = 11) ∨ (u = 11 ∧ v = 9)
instance : DecidableRel adjacent := fun u v => by unfold adjacent; infer_instance

def graph : SimpleGraph Cap where
  Adj := adjacent
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel adjacent)

def template (side : Bool) (v : Cap) : List (Cap ⊕ Column) :=
  let row := CoupledCapTemplates.exchangedTemplate side v
  if v = 3 then row.erase (.inl 10)
  else if v = 10 then row.erase (.inl 3)
  else if v = 9 then row.insertIdx 6 (.inl 11)
  else if v = 11 then row.insertIdx 2 (.inl 9)
  else row

def raw : Raw where
  size := 28
  graph := graph
  adjacencyDecidable := inferInstance
  attach := ThetaCappedBand.attach true
  attachDecidable := CoupledCapTemplates.coupled.attachDecidable
  template := template
  boundary := ThetaCappedBand.boundary true
  gate := 12
  parent := ThetaCappedBand.capTreeParent true
  rank := ThetaCappedBand.capTreeRank true

set_option maxHeartbeats 1000000 in
-- Check the four changed cyclic stars against the complete disk interface.
def certified : Certified where
  toRaw := raw
  templateNodup := by decide +kernel
  templateCaps := by decide +kernel
  templateRow := by decide +kernel
  boundaryDistinct := by decide +kernel
  boundaryAdjacent := by decide +kernel
  halfClosed := by decide +kernel
  halfTriangles := by decide +kernel
  tree := by decide +kernel
  gateAttached := by decide +kernel
  lengthBalance := by decide +kernel

theorem boundary_two : ∀ v : Cap, 12 ≤ v.val → ∃ c d : Column,
    (cycleGraph 16).Adj c d ∧ certified.attach false v c ∧ certified.attach false v d := by
  decide +kernel

theorem locking_edges : graph.Adj 9 10 ∧ graph.Adj 10 11 ∧ graph.Adj 11 9 ∧
    graph.Adj 9 18 ∧ graph.Adj 9 25 ∧ graph.Adj 10 18 ∧ graph.Adj 10 26 ∧
    graph.Adj 11 19 ∧ graph.Adj 11 27 ∧ graph.Adj 18 25 ∧ graph.Adj 18 26 ∧
    graph.Adj 19 26 ∧ graph.Adj 19 27 := by decide +kernel

end FourColor.TwoChordCap
