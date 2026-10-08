import Mettapedia.GraphTheory.Kempe.ComponentChoices
import Mathlib.Data.List.Dedup

/-!
# Finite observations of whole current Kempe components

The boundary records actual component identities before assigning finite
labels. Equal labels mean equal current components. A Boolean decision on
these labels has a physical realization on the entire graph, including
vertices outside the observed boundary. No repair or progress property is
assumed or supplied by the observation.
-/

namespace SimpleGraph.KempeBoundaryProfile

open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

variable {V α : Type*} {G : SimpleGraph V} {n : ℕ}

noncomputable section

open scoped Classical

def tag (C : G.Coloring α) (a b : α) (port : Fin n → V) (i : Fin n) :
    Option (C.bicoloredSubgraph a b).ConnectedComponent :=
  if active : C (port i) = a ∨ C (port i) = b then
    some ((C.bicoloredSubgraph a b).connectedComponentMk ⟨port i,active⟩)
  else none

theorem tag_some (C : G.Coloring α) (a b : α) (port : Fin n → V)
    (i : Fin n) (K : (C.bicoloredSubgraph a b).ConnectedComponent) :
    tag C a b port i = some K ↔ port i ∈ C.kempeComponentSet a b K := by
  classical
  unfold tag
  by_cases active : C (port i) = a ∨ C (port i) = b
  · rw [dite_eq_left active]
    simp only [Option.some.injEq]
    constructor
    · intro same
      exact ⟨active,same⟩
    · rintro ⟨_,same⟩
      exact same
  · rw [dite_eq_right active]
    constructor
    · intro impossible
      cases impossible
    · intro member
      exact (active (C.mem_bicoloredSet_of_mem_kempeComponentSet member)).elim

def components (C : G.Coloring α) (a b : α) (port : Fin n → V) :
    List (C.bicoloredSubgraph a b).ConnectedComponent :=
  ((List.ofFn (tag C a b port)).filterMap id).dedup

theorem mem_components (C : G.Coloring α) (a b : α) (port : Fin n → V)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent) :
    K ∈ components C a b port ↔ ∃ i, port i ∈ C.kempeComponentSet a b K := by
  classical
  simp only [components,List.mem_dedup,List.mem_filterMap,List.mem_ofFn]
  constructor
  · rintro ⟨t,⟨i,rfl⟩,same⟩
    exact ⟨i,(tag_some C a b port i K).mp same⟩
  · rintro ⟨i,member⟩
    exact ⟨tag C a b port i,⟨i,rfl⟩,(tag_some C a b port i K).mpr member⟩

theorem components_length (C : G.Coloring α) (a b : α) (port : Fin n → V) :
    (components C a b port).length ≤ n := by
  classical
  calc
    _ ≤ ((List.ofFn (tag C a b port)).filterMap id).length :=
      (List.dedup_sublist _).length_le
    _ ≤ (List.ofFn (tag C a b port)).length := List.length_filterMap_le _ _
    _ = n := List.length_ofFn

/-- Inactive ports have the sentinel label `n`; active labels are strictly
smaller than the number of observed components. -/
def label (C : G.Coloring α) (a b : α) (port : Fin n → V) (i : Fin n) : ℕ :=
  match tag C a b port i with
  | none => n
  | some K => (components C a b port).idxOf K

theorem label_component (C : G.Coloring α) (a b : α) (port : Fin n → V)
    (i : Fin n) (K : (C.bicoloredSubgraph a b).ConnectedComponent)
    (member : port i ∈ C.kempeComponentSet a b K) :
    label C a b port i = (components C a b port).idxOf K := by
  unfold label
  rw [(tag_some C a b port i K).mpr member]

theorem label_bound (C : G.Coloring α) (a b : α) (port : Fin n → V)
    (i : Fin n) (active : C (port i) = a ∨ C (port i) = b) :
    label C a b port i < (components C a b port).length := by
  classical
  let K := (C.bicoloredSubgraph a b).connectedComponentMk ⟨port i,active⟩
  have member : port i ∈ C.kempeComponentSet a b K :=
    C.mem_kempeComponentSet_self active
  rw [label_component C a b port i K member]
  exact List.idxOf_lt_length_of_mem ((mem_components C a b port K).mpr ⟨i,member⟩)

/-- The finite label records equality of whole actual components, not
merely equality of boundary colours. -/
theorem label_exact (C : G.Coloring α) (a b : α) (port : Fin n → V)
    (i j : Fin n) (K L : (C.bicoloredSubgraph a b).ConnectedComponent)
    (mi : port i ∈ C.kempeComponentSet a b K)
    (mj : port j ∈ C.kempeComponentSet a b L) :
    label C a b port i = label C a b port j ↔ K = L := by
  classical
  rw [label_component C a b port i K mi,label_component C a b port j L mj]
  exact List.idxOf_inj ((mem_components C a b port K).mpr ⟨i,mi⟩)

theorem connected_iff (C : G.Coloring α) (a b : α) (port : Fin n → V)
    (i j : Fin n) (ai : C (port i) = a ∨ C (port i) = b)
    (aj : C (port j) = a ∨ C (port j) = b) :
    label C a b port i = label C a b port j ↔
      port j ∈ C.kempeComponentSet a b
        ((C.bicoloredSubgraph a b).connectedComponentMk ⟨port i,ai⟩) := by
  let K := (C.bicoloredSubgraph a b).connectedComponentMk ⟨port i,ai⟩
  let L := (C.bicoloredSubgraph a b).connectedComponentMk ⟨port j,aj⟩
  have mi : port i ∈ C.kempeComponentSet a b K := C.mem_kempeComponentSet_self ai
  have mj : port j ∈ C.kempeComponentSet a b L := C.mem_kempeComponentSet_self aj
  rw [label_exact C a b port i j K L mi mj]
  constructor
  · intro same
    change port j ∈ C.kempeComponentSet a b K
    rw [same]
    exact mj
  · rintro ⟨_,same⟩
    exact same.symm

/-- An edge between active observed vertices forces equal component
labels. Thus a connected boundary run is never split into independent
decisions. -/
theorem adjacent (C : G.Coloring α) (a b : α) (port : Fin n → V)
    (i j : Fin n) (edge : G.Adj (port i) (port j))
    (ai : C (port i) = a ∨ C (port i) = b)
    (aj : C (port j) = a ∨ C (port j) = b) :
    label C a b port i = label C a b port j :=
  (connected_iff C a b port i j ai aj).mpr
    (C.mem_kempeComponentSet_of_adj (C.mem_kempeComponentSet_self ai) edge aj)

def choices (C : G.Coloring α) (a b : α) (port : Fin n → V) (bits : ℕ → Bool) :
    (C.bicoloredSubgraph a b).ConnectedComponent → Bool :=
  fun K => if K ∈ components C a b port then
    bits ((components C a b port).idxOf K) else false

variable [DecidableEq α]

/-- Boundary switches are interpreted on actual components; components
not observed at any port are left unchanged. -/
def realize (C : G.Coloring α) (a b : α) (port : Fin n → V) (bits : ℕ → Bool) :
    G.Coloring α :=
  KempeComponentChoices.choose C a b (choices C a b port bits)

def update (C : G.Coloring α) (a b : α) (port : Fin n → V) (bits : ℕ → Bool)
    (i : Fin n) : α :=
  if C (port i) = a ∨ C (port i) = b then
    if bits (label C a b port i) then Equiv.swap a b (C (port i)) else C (port i)
  else C (port i)

/-- Every finite-profile choice has exactly the specified boundary
observation in a proper whole-graph colouring. -/
theorem readback (C : G.Coloring α) (a b : α) (port : Fin n → V) (bits : ℕ → Bool)
    (i : Fin n) : realize C a b port bits (port i) = update C a b port bits i := by
  classical
  by_cases active : C (port i) = a ∨ C (port i) = b
  · let K := (C.bicoloredSubgraph a b).connectedComponentMk ⟨port i,active⟩
    have member : port i ∈ C.kempeComponentSet a b K :=
      C.mem_kempeComponentSet_self active
    have observed := (mem_components C a b port K).mpr ⟨i,member⟩
    rw [realize,KempeComponentChoices.component_readback C a b _ K member]
    simp only [choices,ite_eq_left observed,update,ite_eq_left active,
      label_component C a b port i K member]
  · rw [realize,KempeComponentChoices.apply]
    have absent : port i ∉ KempeComponentChoices.selected C a b
        (choices C a b port bits) := by
      intro member
      exact active (KempeComponentChoices.selected_active C a b _ member)
    simp only [ite_eq_right absent,update,ite_eq_right active]

theorem physical [Fintype V] (C : G.Coloring α) (a b : α) (port : Fin n → V)
    (bits : ℕ → Bool) : Nonempty (History C (realize C a b port bits)) :=
  KempeComponentChoices.physical C a b (choices C a b port bits)

end
end SimpleGraph.KempeBoundaryProfile
