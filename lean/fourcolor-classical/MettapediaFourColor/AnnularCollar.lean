import MettapediaFourColor.CoupledCapTemplates
import MettapediaFourColor.CappedAnnulusMap

/-!
# Two annular rows as a geometric cap

The inner pole and its eight triangular attachments are followed by two
sixteen-vertex rows. Contracting the pole, inner row and alternate vertices
of the outer row leaves the original pole/free-port cap. This is a geometric
macro for an even-wheel reduction and degree-three insertions.
-/

namespace FourColor.AnnularCollar

open SimpleGraph AnnularCapData CappedAnnulus
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536

abbrev Cap := Fin 41
abbrev Small := Fin 8
abbrev Column := AnnularCapData.Column

private def memberDecision {α : Type*} [DecidableEq α] (x : α) :
    (xs : List α) → Decidable (x ∈ xs)
  | [] => .isFalse (by simp)
  | y :: ys => by
    letI := memberDecision x ys
    exact decidable_of_iff (x = y ∨ x ∈ ys) List.mem_cons.symm
local instance {α : Type*} [DecidableEq α] (x : α) (xs : List α) : Decidable (x ∈ xs) :=
  memberDecision x xs

def tip (j : Small) : Cap := ⟨j.val + 1,by omega⟩
def petal (c : Column) : Cap := ⟨9 + c.val,by omega⟩
def outer (c : Column) : Cap := ⟨25 + c.val,by omega⟩
def first (j : Small) : Column := ⟨2*j.val,by omega⟩
def reflect (c : Column) : Column := ⟨15-c.val,by omega⟩

inductive Place | root | tip (j : Small) | petal (c : Column) | outer (c : Column)
  deriving DecidableEq, Fintype

def ofPlace : Place → Cap
  | .root => 0
  | .tip j => tip j
  | .petal c => petal c
  | .outer c => outer c

def position (v : Cap) : Place :=
  if zero : v = 0 then .root
  else if below : v.val < 9 then .tip ⟨v.val-1,by
    have nz : v.val ≠ 0 := fun h => zero (Fin.ext h)
    omega⟩
  else if below : v.val < 25 then .petal ⟨v.val-9,by omega⟩
  else .outer ⟨v.val-25,by have := v.isLt; omega⟩

def placeAdj : Place → Place → Prop
  | .root,.tip _ | .tip _,.root | .root,.petal _ | .petal _,.root => True
  | .petal c,.petal d | .outer c,.outer d => (cycleGraph 16).Adj c d
  | .tip j,.petal c | .petal c,.tip j => c = first j ∨ c = first j+1
  | .petal c,.outer d | .outer d,.petal c => d = c ∨ d = c+1
  | _,_ => False

instance : DecidableRel placeAdj := by
  rintro (_ | j | c | c) (_ | k | d | d) <;> dsimp only [placeAdj] <;> infer_instance

theorem position_ofPlace : ∀ p : Place, position (ofPlace p) = p := by decide +kernel

theorem ofPlace_position (v : Cap) : ofPlace (position v) = v := by
  by_cases zero : v = 0
  · subst v; rfl
  have positive : 0 < v.val := by
    have nz : v.val ≠ 0 := fun h => zero (Fin.ext h)
    omega
  unfold position
  rw [dite_eq_right zero]
  split_ifs with below9 below25
  all_goals
    apply Fin.ext
    dsimp [ofPlace,tip,petal,outer]
    omega

def adjacent (u v : Cap) : Prop := placeAdj (position u) (position v)
instance : DecidableRel adjacent := fun u v =>
  inferInstanceAs (Decidable (placeAdj (position u) (position v)))

def graph : SimpleGraph Cap where
  Adj := adjacent
  symm := ⟨fun {u v} h => (by decide +kernel : ∀ p q : Place, placeAdj p q → placeAdj q p)
    (position u) (position v) h⟩
  loopless := ⟨fun u => (by decide +kernel : ∀ p : Place, ¬placeAdj p p) (position u)⟩

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel adjacent)

@[simp] theorem adj_ofPlace (p q : Place) : graph.Adj (ofPlace p) (ofPlace q) ↔ placeAdj p q := by
  simp only [graph,adjacent,position_ofPlace]

def oldLift : Fin 9 ⊕ Column → Cap
  | .inl v => ⟨v.val,by omega⟩
  | .inr c => petal c

def rightTemplate (v : Cap) : List (Cap ⊕ Column) :=
  if below : v.val < 9 then
    ((CoupledCapTemplates.collapsed.template true ⟨v.val,below⟩).map oldLift).map Sum.inl
  else if below : v.val < 25 then
    let c : Column := ⟨v.val-9,by omega⟩
    let ends : Fin 9 × Fin 9 := CoupledCapTemplates.collapsed.boundary true c
    [.inl (petal (c+15)),.inl ⟨ends.1.val,by have := ends.1.isLt; omega⟩,
     .inl ⟨ends.2.val,by have := ends.2.isLt; omega⟩,
     .inl (petal (c+1)),.inl (outer (c+1)),.inl (outer c)]
  else
    let c : Column := ⟨v.val-25,by have := v.isLt; omega⟩
    [.inl (outer (c+15)),.inl (petal (c+15)),.inl (petal c),
     .inl (outer (c+1)),.inr (c+1),.inr c]

def template (side : Bool) (v : Cap) : List (Cap ⊕ Column) :=
  if side then rightTemplate v else (rightTemplate v).map (Sum.map id reflect)

def boundary (side : Bool) (c : Column) : Cap × Cap :=
  let c := if side then c else reflect c
  (outer (c+15),outer c)

def attach (side : Bool) (v : Cap) (c : Column) : Prop :=
  v = (boundary side c).1 ∨ v = (boundary side c).2

instance (side : Bool) : DecidableRel (attach side) := fun v c => by unfold attach; infer_instance

def parent (v : Cap) : Cap :=
  if v = 0 then 9 else if v.val < 9 then 0
  else if below : v.val < 25 then ⟨v.val+16,by omega⟩
  else if last : v = 40 then v else ⟨v.val+1,by
    have h := v.isLt
    have different : v.val ≠ 40 := fun eq => last (Fin.ext eq)
    omega⟩

def rank (v : Cap) : ℕ :=
  if v = 0 then 33 else if v.val < 9 then 34
  else 40-v.val

def raw : Raw where
  size := 41
  graph := graph
  adjacencyDecidable := inferInstance
  attach := attach
  attachDecidable := inferInstance
  template := template
  boundary := boundary
  gate := 40
  parent := parent
  rank := rank

set_option maxHeartbeats 2000000 in
-- A single finite geometric template is shared by every annular length.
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

def cluster : Set Cap := {v | v.val < 25 ∨ (v.val-25)%2 = 1}
def active : Set Cap := {v | 1 ≤ v.val ∧ v.val < 25}
instance : DecidablePred (· ∈ cluster) := fun _ => inferInstanceAs (Decidable (_ ∨ _))
instance : DecidablePred (· ∈ active) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

def collapse (side : Bool) (v : Cap) : Fin 9 :=
  if inside : v ∈ cluster then 0 else
    ⟨if side then (v.val-25)/2+1 else 8-(v.val-25)/2,by
      have h := v.isLt
      change ¬(v.val < 25 ∨ (v.val-25)%2 = 1) at inside
      split_ifs <;> omega⟩

set_option maxHeartbeats 2000000 in
-- Complete edge and attachment lifts for the same fixed geometric collar.
def projection : CapMap certified CoupledCapTemplates.collapsed where
  value := collapse
  surjective := by decide +kernel
  edge_sound := by decide +kernel
  attach_sound := by decide +kernel
  edge_complete := by decide +kernel
  attach_complete := by decide +kernel

theorem collapse_fibres : ∀ side : Bool, ∀ u v : Cap,
    collapse side u = collapse side v ↔ u = v ∨ u ∈ cluster ∧ v ∈ cluster := by
  decide +kernel

theorem unattached : ∀ side : Bool, ∀ v : Cap, ∀ c : Column,
    attach side v c → v ∉ active := by decide +kernel

end FourColor.AnnularCollar
