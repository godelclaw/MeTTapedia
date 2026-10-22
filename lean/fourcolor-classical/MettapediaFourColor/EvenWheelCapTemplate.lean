import MettapediaFourColor.AnnularCapData
import MettapediaFourColor.MatchedWheelOccurrence

/-!
# A Franklin wheel cap on the common annular interface

One degree-eight hub, eight degree-six petals, eight independent hats
and eight free ports supply the existing even-cycle repair. The boundary
alternates hats and free ports in exactly the ordered sixteen-column
interface. Both cap orientations are certified independently of colouring.
-/

namespace FourColor.EvenWheelCapTemplate

open SimpleGraph AnnularCapData

set_option maxRecDepth 65536

abbrev Cap := Fin 25
abbrev Rim := Fin 8

private def memberDecision {α : Type*} [DecidableEq α] (x : α) :
    (xs : List α) → Decidable (x ∈ xs)
  | [] => .isFalse (by simp)
  | y :: ys => by
    letI := memberDecision x ys
    exact decidable_of_iff (x = y ∨ x ∈ ys) List.mem_cons.symm
local instance {α : Type*} [DecidableEq α] (x : α) (xs : List α) : Decidable (x ∈ xs) :=
  memberDecision x xs

def petal (i : Rim) : Cap := ⟨1 + i.val,by omega⟩
def hat (i : Rim) : Cap := ⟨9 + i.val,by omega⟩
def free (i : Rim) : Cap := ⟨17 + i.val,by omega⟩
def column (i : Rim) : Column := ⟨2 * i.val,by omega⟩
def flipColumn (c : Column) : Column := ⟨15 - c.val,by omega⟩

def leftTemplate (v : Cap) : List (Cap ⊕ Column) :=
  if v.val = 0 then (List.finRange 8).map (fun i => .inl (petal i))
  else if bound : v.val < 9 then
    let i : Rim := ⟨v.val - 1,by omega⟩
    [.inl 0,.inl (petal (i - 1)),.inl (hat i),.inl (free i),
     .inl (hat (i + 1)),.inl (petal (i + 1))]
  else if bound : v.val < 17 then
    let i : Rim := ⟨v.val - 9,by omega⟩
    [.inl (petal i),.inl (petal (i - 1)),.inl (free (i - 1)),
     .inr (column i + 15),.inr (column i),.inl (free i)]
  else
    let i : Rim := ⟨v.val - 17,by have := v.isLt; omega⟩
    [.inl (petal i),.inl (hat i),.inr (column i),.inr (column i + 1),.inl (hat (i + 1))]

def template (side : Bool) (v : Cap) : List (Cap ⊕ Column) :=
  if side then (leftTemplate v).map (Sum.map id flipColumn) else leftTemplate v

def adjacent (u v : Cap) : Prop := .inl v ∈ leftTemplate u

instance : DecidableRel adjacent := fun u v => memberDecision (.inl v) (leftTemplate u)

def graph : SimpleGraph Cap where
  Adj := adjacent
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel adjacent)

def leftBoundary (c : Column) : Cap × Cap :=
  let i : Rim := ⟨c.val / 2,by omega⟩
  if c.val % 2 = 0 then (free i,hat i) else (hat (i + 1),free i)

def boundary (side : Bool) (c : Column) : Cap × Cap :=
  leftBoundary (if side then flipColumn c else c)

def attach (side : Bool) (v : Cap) (c : Column) : Prop :=
  v = (boundary side c).1 ∨ v = (boundary side c).2

instance (side : Bool) : DecidableRel (attach side) := fun v c => by unfold attach; infer_instance

def parent (v : Cap) : Cap :=
  if v = 0 then 1 else if v = 1 then 9 else if v.val < 9 then 0
  else ⟨v.val - 8,by have := v.isLt; omega⟩

def rank (v : Cap) : ℕ :=
  if v = 9 then 0 else if v = 1 then 1 else if v = 0 then 2
  else if v.val < 9 then 3 else if v.val < 17 then 4 else 5

def raw : Raw where
  size := 25
  graph := graph
  adjacencyDecidable := inferInstance
  attach := attach
  attachDecidable := inferInstance
  template := template
  boundary := boundary
  gate := 9
  parent := parent
  rank := rank

set_option maxHeartbeats 1000000 in
-- Certify both finite oriented disks once; annular length is handled uniformly.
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

def occurrence : MatchedWheelOccurrence.Data graph where
  n := 6
  even := by decide +kernel
  hub := 0
  petal := petal
  petal_injective := by decide +kernel
  hub_ne_petal := by decide +kernel
  hub_adj := by decide +kernel
  rim_adj := by decide +kernel
  hats := {v | 9 ≤ v.val ∧ v.val < 17}
  hat_ne_hub := by decide +kernel
  hat_ne_petal := by decide +kernel
  independent := by decide +kernel
  incident := by decide +kernel
  free := free
  free_ne_hub := by decide +kernel
  free_ne_petal := by decide +kernel
  free_not_hat := by decide +kernel
  free_adj := by decide +kernel
  attachments := by decide +kernel

theorem active_not_attached : ∀ side : Bool, ∀ i : Rim, ∀ c : Column,
    ¬ attach side (petal i) c := by decide +kernel

end FourColor.EvenWheelCapTemplate
