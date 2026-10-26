import MettapediaFourColor.BinaryBoundaryAnnulus
import MettapediaFourColor.CappedAnnulusCluster
import MettapediaFourColor.TwoChordCapField

/-!
# Collapsing a disk with eight independent free boundary vertices

The connected interior, its ordered attachments and actual incident edges
determine the same nine-vertex quotient at every disk size. This is a
geometric operation. Colouring reconstruction is a separate obligation.
-/

namespace FourColor.AlternatingCapCollapse

open SimpleGraph CappedAnnulus
set_option backward.isDefEq.respectTransparency false

abbrev Free := Fin 8
abbrev Small := Fin 9
def shifted (side : Bool) (i : Free) : Free := if side then TwoChordCap.mirror i else i
def port (i : Free) : Small := ⟨i.val+1,by omega⟩
def firstColumn (i : Free) : Column := ⟨2*i.val,by omega⟩
theorem first_index : ∀ i : Free, BinaryBoundaryAnnulus.freeIndex (firstColumn i) = i := by
  decide +kernel
theorem shifted_injective : ∀ side : Bool, Function.Injective (shifted side) := by decide +kernel
theorem shifted_twice : ∀ side : Bool, ∀ i : Free, shifted side (shifted side i) = i := by decide +kernel
theorem port_injective : Function.Injective port := by decide +kernel
theorem port_nonzero : ∀ i : Free, port i ≠ 0 := by decide +kernel
theorem port_index : ∀ v : Small, ∀ h : v ≠ 0, port (BinaryBoundaryAnnulus.portIndex v h) = v := by
  decide +kernel
theorem small_ports : ∀ side : Bool, ∀ i : Free, ∀ c : Column,
    CoupledCapTemplates.collapsed.attach side (port i) c ↔ BinaryBoundaryAnnulus.freeIndex c = i := by
  decide +kernel
theorem small_root : ∀ side : Bool, ∀ c : Column, CoupledCapTemplates.collapsed.attach side 0 c := by
  decide +kernel

theorem left_port (b : Free → Color) (i : Free) :
    BinaryBoundaryAnnulus.leftValue b (port i) = b i := by
  have nonzero := port_nonzero i
  have index : BinaryBoundaryAnnulus.portIndex (port i) nonzero = i := by
    apply port_injective
    exact port_index (port i) nonzero
  simp only [BinaryBoundaryAnnulus.leftValue,dite_eq_right nonzero,index]

def inside {A : CapData} (free : Free ↪ Cap A) : Set (Cap A) := {v | ∀ i, v ≠ free i}

structure Data (A : CapData) where
  free : Free ↪ Cap A
  neighbour : Free → Cap A
  neighbourInside : ∀ i, neighbour i ∈ inside free
  neighbourEdge : ∀ i, A.graph.Adj (free i) (neighbour i)
  noFreeEdges : ∀ i j, ¬A.graph.Adj (free i) (free j)
  freeAttach : ∀ side i c, A.attach side (free i) c ↔
    BinaryBoundaryAnnulus.freeIndex c = shifted side i
  rigidAttach : ∀ side c, ∃ v ∈ inside free, A.attach side v c
  connected : (A.graph.induce (inside free)).Connected
  gateInside : A.gate ∈ inside free

noncomputable section
attribute [local instance] Classical.propDecidable

namespace Data
variable {A : CapData} (D : Data A)

def collapse (side : Bool) (v : Cap A) : Small :=
  if h : ∃ i, D.free i = v then port (shifted side h.choose) else 0

theorem collapse_free (side : Bool) (i : Free) : collapse D side (D.free i) = port (shifted side i) := by
  have found : ∃ j, D.free j = D.free i := ⟨i,rfl⟩
  simp only [collapse,dite_eq_left found]
  exact congrArg (fun j => port (shifted side j)) (D.free.injective found.choose_spec)

theorem collapse_inside (side : Bool) (v : Cap A) (h : v ∈ inside D.free) : collapse D side v = 0 := by
  have missing : ¬∃ i, D.free i = v := by rintro ⟨i,same⟩; exact h i same.symm
  simp only [collapse,dite_eq_right missing]

theorem cases_vertex (v : Cap A) : v ∈ inside D.free ∨ ∃ i, v = D.free i := by
  by_cases h : ∃ i, D.free i = v
  · exact Or.inr (by obtain ⟨i,rfl⟩ := h; exact ⟨i,rfl⟩)
  · exact Or.inl (fun i same => h ⟨i,same.symm⟩)

theorem fibres (side : Bool) (u v : Cap A) : collapse D side u = collapse D side v ↔
    u = v ∨ u ∈ inside D.free ∧ v ∈ inside D.free := by
  constructor
  · intro same
    rcases D.cases_vertex u with hu | ⟨i,rfl⟩
    · rcases D.cases_vertex v with hv | ⟨j,rfl⟩
      · exact Or.inr ⟨hu,hv⟩
      · rw [D.collapse_inside side _ hu,D.collapse_free] at same
        exact (port_nonzero _ same.symm).elim
    · rcases D.cases_vertex v with hv | ⟨j,rfl⟩
      · rw [D.collapse_free,D.collapse_inside side _ hv] at same
        exact (port_nonzero _ same).elim
      · rw [D.collapse_free,D.collapse_free] at same
        exact Or.inl (congrArg D.free (shifted_injective side (port_injective same)))
  · rintro (rfl | ⟨hu,hv⟩)
    · rfl
    · rw [D.collapse_inside side _ hu,D.collapse_inside side _ hv]

theorem lift_nonzero (side : Bool) (v : Small) (nonzero : v ≠ 0) :
    ∃ i : Free, collapse D side (D.free i) = v := by
  let j := BinaryBoundaryAnnulus.portIndex v nonzero
  refine ⟨shifted side j,?_⟩
  rw [D.collapse_free,shifted_twice]
  exact port_index v nonzero

theorem surjective (side : Bool) : Function.Surjective (collapse D side) := by
  intro v
  by_cases zero : v=0
  · subst v
    exact ⟨A.gate,D.collapse_inside side _ D.gateInside⟩
  · obtain ⟨i,same⟩ := D.lift_nonzero side v zero
    exact ⟨D.free i,same⟩

theorem edge_sound (side : Bool) (u v : Cap A) (edge : A.graph.Adj u v) :
    collapse D side u = collapse D side v ∨
      CoupledCapTemplates.collapsed.graph.Adj (collapse D side u) (collapse D side v) := by
  rcases D.cases_vertex u with hu | ⟨i,rfl⟩
  · rcases D.cases_vertex v with hv | ⟨j,rfl⟩
    · exact Or.inl ((D.collapse_inside side _ hu).trans (D.collapse_inside side _ hv).symm)
    · apply Or.inr
      rw [D.collapse_inside side _ hu,D.collapse_free,BinaryBoundaryAnnulus.small_graph]
      exact Or.inl ⟨rfl,port_nonzero _⟩
  · rcases D.cases_vertex v with hv | ⟨j,rfl⟩
    · apply Or.inr
      rw [D.collapse_free,D.collapse_inside side _ hv,BinaryBoundaryAnnulus.small_graph]
      exact Or.inr ⟨rfl,port_nonzero _⟩
    · exact (D.noFreeEdges i j edge).elim

theorem attach_sound (side : Bool) (v : Cap A) (c : Column) (attached : A.attach side v c) :
    CoupledCapTemplates.collapsed.attach side (collapse D side v) c := by
  rcases D.cases_vertex v with h | ⟨i,rfl⟩
  · rw [D.collapse_inside side _ h]
    exact small_root side c
  · rw [D.collapse_free,small_ports]
    exact (D.freeAttach side i c).mp attached

theorem edge_complete (side : Bool) (u v : Small)
    (edge : CoupledCapTemplates.collapsed.graph.Adj u v) :
    ∃ x y, A.graph.Adj x y ∧ collapse D side x = u ∧ collapse D side y = v := by
  rcases (BinaryBoundaryAnnulus.small_graph u v).mp edge with ⟨rfl,nonzero⟩ | ⟨rfl,nonzero⟩
  · obtain ⟨i,same⟩ := D.lift_nonzero side v nonzero
    exact ⟨D.neighbour i,D.free i,(D.neighbourEdge i).symm,
      D.collapse_inside side _ (D.neighbourInside i),same⟩
  · obtain ⟨i,same⟩ := D.lift_nonzero side u nonzero
    exact ⟨D.free i,D.neighbour i,D.neighbourEdge i,same,
      D.collapse_inside side _ (D.neighbourInside i)⟩

theorem attach_complete (side : Bool) (v : Small) (c : Column)
    (attached : CoupledCapTemplates.collapsed.attach side v c) :
    ∃ x, A.attach side x c ∧ collapse D side x = v := by
  by_cases zero : v=0
  · subst v
    obtain ⟨x,inside,source⟩ := D.rigidAttach side c
    exact ⟨x,source,D.collapse_inside side _ inside⟩
  · obtain ⟨i,same⟩ := D.lift_nonzero side v zero
    refine ⟨D.free i,?_,same⟩
    apply (D.freeAttach side i c).mpr
    rw [← same,D.collapse_free,small_ports] at attached
    exact attached

def projection : CapMap A CoupledCapTemplates.collapsed where
  value := D.collapse
  surjective := D.surjective
  edge_sound := D.edge_sound
  attach_sound := D.attach_sound
  edge_complete := D.edge_complete
  attach_complete := D.attach_complete

def outsideColumn (side : Bool) (v : Cap A) : Column :=
  if h : ∃ i, D.free i = v then firstColumn (shifted side h.choose) else 0

theorem outside_attached (side : Bool) (v : Cap A) (outside : v ∉ inside D.free) :
    A.attach side v (D.outsideColumn side v) := by
  have found : ∃ i, D.free i = v := by
    by_contra missing
    exact outside (fun i same => missing ⟨i,same.symm⟩)
  simp only [outsideColumn,dite_eq_left found]
  have source : A.attach side (D.free found.choose) (firstColumn (shifted side found.choose)) :=
    (D.freeAttach side _ _).mpr (first_index _)
  exact Eq.mp (congrArg
    (fun w => A.attach side w (firstColumn (shifted side found.choose))) found.choose_spec) source

def clusterData : CapCluster D.projection where
  cluster := inside D.free
  connected := D.connected
  gate_inside := D.gateInside
  fibres := D.fibres
  outsideColumn := D.outsideColumn
  outsideAttached := D.outside_attached

end Data
end
end FourColor.AlternatingCapCollapse
