import MettapediaFourColor.AnnularCapData
import MettapediaFourColor.ThetaCappedBandTriangulation

/-!
# Independently certified coupled and diagonally exchanged caps

The exchanged cap removes edge 0--3 and inserts edge 1--7, inside the
coupled disk. Its entire boundary and all annular attachments remain
literal. Complete cyclic stars and local faces certify the new geometry.
The original collapsed and coupled templates are reused with their proofs.
-/

namespace FourColor.CoupledCapTemplates

open SimpleGraph AnnularCapData

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536

private def memberDecision {α : Type*} [DecidableEq α] (x : α) :
    (xs : List α) → Decidable (x ∈ xs)
  | [] => .isFalse (by simp)
  | y :: ys => by
    letI := memberDecision x ys
    exact decidable_of_iff (x = y ∨ x ∈ ys) List.mem_cons.symm
local instance {α : Type*} [DecidableEq α] (x : α) (xs : List α) : Decidable (x ∈ xs) :=
  memberDecision x xs

set_option maxHeartbeats 1000000 in
-- Check both inherited finite cap orientations against the common interface.
def original (full : Bool) : Certified where
  size := ThetaCappedBand.capSize full
  graph := ⟨ThetaCappedBand.capAdj full,⟨ThetaCappedBand.cap_symm full⟩,
    ⟨ThetaCappedBand.cap_loopless full⟩⟩
  adjacencyDecidable := inferInstance
  attach := ThetaCappedBand.attach full
  attachDecidable := inferInstance
  template := ThetaCappedBand.capTemplate full
  boundary := ThetaCappedBand.boundary full
  gate := ThetaCappedBand.gate full
  parent := ThetaCappedBand.capTreeParent full
  rank := ThetaCappedBand.capTreeRank full
  templateNodup := ThetaCappedBand.cap_template_nodup full
  templateCaps := ThetaCappedBand.cap_template_caps full
  templateRow := ThetaCappedBand.cap_template_row full
  boundaryDistinct := ThetaCappedBand.boundary_distinct full
  boundaryAdjacent := ThetaCappedBand.boundary_adjacent full
  halfClosed := by cases full <;> decide +kernel
  halfTriangles := by cases full <;> decide +kernel
  tree := ThetaCappedBand.cap_tree full
  gateAttached := ThetaCappedBand.gate_attached full
  lengthBalance := ThetaCappedBand.cap_length_balance full

abbrev collapsed : Certified := original false
abbrev coupled : Certified := original true
abbrev Cap := Fin 28

def exchangedAdj (u v : Cap) : Prop :=
  (ThetaCappedBand.capAdj true u v ∧
    ¬ ((u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0))) ∨
  (u = 1 ∧ v = 7) ∨ (u = 7 ∧ v = 1)

instance : DecidableRel exchangedAdj := fun u v => by unfold exchangedAdj; infer_instance

def exchangedGraph : SimpleGraph Cap where
  Adj := exchangedAdj
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel exchangedGraph.Adj := inferInstanceAs (DecidableRel exchangedAdj)

def exchangedTemplate (side : Bool) (v : Cap) : List (Cap ⊕ Column) :=
  let row := ThetaCappedBand.capTemplate true side v
  if v = 0 then row.erase (.inl 3)
  else if v = 3 then row.erase (.inl 0)
  else if v = 1 then row.insertIdx 1 (.inl 7)
  else if v = 7 then row.insertIdx 0 (.inl 1)
  else row

def exchangedRaw : Raw where
  size := 28
  graph := exchangedGraph
  adjacencyDecidable := inferInstance
  attach := ThetaCappedBand.attach true
  attachDecidable := inferInstance
  template := exchangedTemplate
  boundary := ThetaCappedBand.boundary true
  gate := 12
  parent := ThetaCappedBand.capTreeParent true
  rank := ThetaCappedBand.capTreeRank true

set_option maxHeartbeats 1000000 in
-- Check the complete finite disk, including the four changed cyclic stars.
def exchanged : Certified where
  toRaw := exchangedRaw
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

end FourColor.CoupledCapTemplates
