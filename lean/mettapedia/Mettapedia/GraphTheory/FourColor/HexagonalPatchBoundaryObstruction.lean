import Mettapedia.GraphTheory.FourColor.IncidenceKempeSwitch
import Mettapedia.GraphTheory.Kempe.AnchoredChains

/-! # A hexagonal patch need not mix with its boundary fixed

The retained vertices are the corners of seven hexagons: one central hexagon
and its six neighbours. Twelve dangling edges complete every vertex to degree
three. Two proper edge colourings have identical ordered port colours. In the
first colouring every bichromatic component reaches a port. Consequently any
Kempe history fixing all ports at every step is stationary and cannot reach
the other colouring. No bound on history length or choice of colour pairs is
imposed. `HexagonalPatchBoundaryGeometry` checks the literal plane patch.

This refutes boundary-fixed mixing on hexagonal patches, not unrestricted
exterior Kempe reachability or the native L0 repair contract.
-/

namespace Mettapedia.GraphTheory.FourColor.HexagonalPatchBoundaryObstruction

open _root_.SimpleGraph GoertzelV24ForkInterfaceSupport

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

abbrev Vertex := Fin 24
abbrev Edge := Fin 42

def internalEnds : Fin 30 → Vertex × Vertex :=
  ![(0,2),(0,3),(1,3),(1,4),(2,5),(3,6),(4,7),(5,8),(5,9),(6,9),(6,10),(7,10),(7,11),(8,12),(9,13),(10,14),(11,15),(12,16),(13,16),(13,17),(14,17),(14,18),(15,18),(16,19),(17,20),(18,21),(19,22),(20,22),(20,23),(21,23)]

def portVertex : Fin 12 → Vertex :=
  ![0,2,8,12,19,22,23,21,15,11,4,1]

def incidence (e : Edge) : Finset Vertex :=
  if h : e.val < 30 then
    {(internalEnds ⟨e.val,h⟩).1, (internalEnds ⟨e.val,h⟩).2}
  else {portVertex ⟨e.val-30,by omega⟩}

def port (i : Fin 12) : Edge := ⟨30+i.val,by omega⟩
def boundary : Set Edge := {e | 30 ≤ e.val}
def exterior := IncidenceKempeSwitch.graph incidence Finset.univ
abbrev Field := exterior.Coloring (Fin 3)

instance : DecidableRel exterior.Adj := IncidenceKempeSwitch.graphDecidableRel _ _
instance (e : Edge) : Decidable (e ∈ boundary) :=
  inferInstanceAs (Decidable (30 ≤ e.val))

def initialAssignment : Edge → Fin 3 :=
  ![2,1,2,1,1,0,2,2,0,1,2,0,1,1,2,1,0,2,0,1,0,2,1,1,2,0,2,1,0,1,0,0,0,0,0,0,2,2,2,2,0,0]

def otherAssignment : Edge → Fin 3 :=
  ![1,2,1,2,2,0,1,1,0,2,1,2,0,2,1,0,1,1,0,2,1,2,0,2,0,1,1,2,1,0,0,0,0,0,0,0,2,2,2,2,0,0]

theorem complete_stars : ∀ v : Vertex,
    (Finset.univ.filter (fun e : Edge => v ∈ incidence e)).card = 3 := by decide +kernel

theorem initial_proper : Proper incidence Finset.univ initialAssignment := by decide +kernel
theorem other_proper : Proper incidence Finset.univ otherAssignment := by decide +kernel

def initial : Field := IncidenceKempeSwitch.colouring _ _ _ initial_proper
def other : Field := IncidenceKempeSwitch.colouring _ _ _ other_proper

theorem port_mem_boundary (i : Fin 12) : port i ∈ boundary := by simp [port,boundary]
theorem boundary_iff (e : Edge) : e ∈ boundary ↔ ∃ i, port i = e := by
  constructor
  · intro h
    refine ⟨⟨e.val-30,by change 30 ≤ e.val at h; omega⟩,?_⟩
    apply Fin.ext
    change 30 + (e.val-30) = e.val
    change 30 ≤ e.val at h
    omega
  · rintro ⟨i,rfl⟩; exact port_mem_boundary i

theorem same_ports : ∀ i, initial (port i) = other (port i) := by decide +kernel

theorem same_boundary : initial.boundaryWord boundary = other.boundaryWord boundary := by
  apply Coloring.boundaryWord_eq_iff.mpr
  intro e he
  obtain ⟨i,rfl⟩ := (boundary_iff e).mp he
  exact same_ports i

theorem different : initial ≠ other := by
  intro h
  exact (by decide : initial 0 ≠ other 0) (congrArg (fun C : Field => C 0) h)

def chainData : List (Fin 3 × Fin 3 × List Edge) :=
  [(0,1,[30,1,5,9,8,4,31]),(0,1,[40,3,41]),(0,1,[34,23,18,19,20,15,11,12,16,22,25,29,28,27,35]),(0,1,[32,13,33]),(0,2,[30,0,31]),(0,2,[40,6,11,10,5,2,41]),(0,2,[32,7,8,14,18,17,33]),(0,2,[38,16,39]),(0,2,[36,28,24,20,21,25,37]),(0,2,[34,26,35]),(1,2,[38,22,21,15,10,9,14,19,24,27,26,23,17,13,7,4,0,1,2,3,6,12,39]),(1,2,[36,29,37])]

def row (i : Fin 12) := chainData.get ⟨i.val,i.isLt⟩
def chain (i : Fin 12) := (row i).2.2

theorem chains_connected : ∀ i, (chain i).IsChain exterior.Adj := by decide +kernel
theorem chains_active : ∀ i, ∀ e ∈ chain i,
    initial e = (row i).1 ∨ initial e = (row i).2.1 := by decide +kernel
theorem chains_anchored : ∀ i, ∃ e ∈ chain i, e ∈ boundary := by decide +kernel
theorem chains_cover : ∀ a b : Fin 3, a ≠ b → ∀ e : Edge,
    (initial e = a ∨ initial e = b) → ∃ i : Fin 12,
      ((row i).1 = a ∧ (row i).2.1 = b ∨ (row i).1 = b ∧ (row i).2.1 = a) ∧
      e ∈ chain i := by decide +kernel

theorem transparent : initial.IsTransparent boundary := by
  apply initial.isTransparent_of_chains
  intro a b hab e he
  obtain ⟨i,pair,member⟩ := chains_cover a b hab e he
  refine ⟨chain i,chains_connected i,?_,member,chains_anchored i⟩
  intro x hx
  have h := chains_active i x hx
  rcases pair with ⟨ha,hb⟩ | ⟨hb,ha⟩
  · simpa only [ha,hb] using h
  · simpa only [ha,hb,or_comm] using h

def BoundaryFixedStep (C D : Field) : Prop :=
  exterior.KempeStep C D ∧ D.boundaryWord boundary = C.boundaryWord boundary

/-- Arbitrarily long histories and all colour pairs are covered. -/
theorem history_fixed (D : Field)
    (history : Relation.ReflTransGen BoundaryFixedStep initial D) : D = initial :=
  transparent.eq_of_boundary_fixed_history history

theorem no_boundary_fixed_history :
    ¬ Relation.ReflTransGen BoundaryFixedStep initial other := by
  intro history
  exact different (history_fixed other history).symm

/-- Equal complete boundary colours do not imply relative Kempe mixing,
even for the all-hexagon plane patch checked in the companion module. -/
theorem counterexample : ∃ C D : Field,
    C.boundaryWord boundary = D.boundaryWord boundary ∧
    ¬ Relation.ReflTransGen BoundaryFixedStep C D :=
  ⟨initial,other,same_boundary,no_boundary_fixed_history⟩

end Mettapedia.GraphTheory.FourColor.HexagonalPatchBoundaryObstruction
