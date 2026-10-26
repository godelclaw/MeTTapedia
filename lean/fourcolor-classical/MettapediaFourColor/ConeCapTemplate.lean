import MettapediaFourColor.AnnularCapData

/-! # A conical disk for exposing an ordered mesh boundary -/

namespace FourColor.ConeCapTemplate

open SimpleGraph AnnularCapData
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

abbrev Cap := Fin 17

private def memberDecision {α : Type*} [DecidableEq α] (x : α) :
    (xs : List α) → Decidable (x ∈ xs)
  | [] => .isFalse (by simp)
  | y :: ys => by
    letI := memberDecision x ys
    exact decidable_of_iff (x = y ∨ x ∈ ys) List.mem_cons.symm
local instance {α : Type*} [DecidableEq α] (x : α) (xs : List α) : Decidable (x ∈ xs) :=
  memberDecision x xs

def rim (c : Column) : Cap := ⟨c.val+1,by omega⟩
def column (v : Cap) : Column := ⟨(v.val-1)%16,Nat.mod_lt _ (by decide)⟩
def reflect (c : Column) : Column := ⟨15-c.val,by omega⟩
def facing (side : Bool) (c : Column) : Column := if side then reflect c else c

def leftTemplate (v : Cap) : List (Cap ⊕ Column) :=
  if v=0 then (List.finRange 16).map (fun c => .inl (rim c))
  else let c := column v
    [.inl 0,.inl (rim (c+15)),.inr (c+15),.inr c,.inl (rim (c+1))]
def template (side : Bool) (v : Cap) : List (Cap ⊕ Column) :=
  (leftTemplate v).map (Sum.map id (facing side))
def adjacent (u v : Cap) : Prop := .inl v ∈ leftTemplate u
instance : DecidableRel adjacent := fun _ _ => inferInstanceAs (Decidable (_ ∈ leftTemplate _))
def graph : SimpleGraph Cap where
  Adj := adjacent
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel adjacent)
def boundary (side : Bool) (c : Column) : Cap × Cap :=
  (rim (facing side c+1),rim (facing side c))
def attach (side : Bool) (v : Cap) (c : Column) : Prop :=
  v = (boundary side c).1 ∨ v = (boundary side c).2
instance (side : Bool) : DecidableRel (attach side) := fun _ _ => by unfold attach; infer_instance
def parent (v : Cap) : Cap := if v=0 then 1 else 0
def rank (v : Cap) : ℕ := if v=1 then 0 else if v=0 then 1 else 2

def raw : Raw where
  size := 17
  graph := graph
  adjacencyDecidable := inferInstance
  attach := attach
  attachDecidable := inferInstance
  template := template
  boundary := boundary
  gate := 1
  parent := parent
  rank := rank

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

theorem rim_injective : Function.Injective rim := by decide +kernel
theorem column_rim : ∀ c : Column, column (rim c) = c := by decide +kernel
theorem rim_column : ∀ v : Cap, v ≠ 0 → rim (column v) = v := by decide +kernel
theorem rim_nonzero : ∀ c : Column, rim c ≠ 0 := by decide +kernel
theorem apex_unattached : ∀ c : Column, ¬attach false 0 c := by decide +kernel
theorem rim_attachment : ∀ c d : Column,
    attach false (rim c) d ↔ d = c ∨ d = c+15 := by decide +kernel
theorem rim_members : ∀ c : Column,
    .inr (c+15) ∈ template false (rim c) ∧ .inr c ∈ template false (rim c) ∧
      .inl (rim (c+15)) ∈ template false (rim c) := by decide +kernel
theorem rim_edges : ∀ c : Column, graph.Adj (rim c) (rim (c+15)) ∧
    graph.Adj (rim c) (rim (c+1)) := by decide +kernel

theorem rim_turns : ∀ c : Column,
    (template false (rim c)).formPerm (.inr (c+15)) = .inr c ∧
    (template false (rim c)).formPerm (.inr c) = .inl (rim (c+1)) ∧
    (template false (rim c)).formPerm (.inl (rim (c+15))) = .inr (c+15) := by decide +kernel

end FourColor.ConeCapTemplate
