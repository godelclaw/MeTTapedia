import MettapediaFourColor.OctahedralJunctionMesh
import MettapediaFourColor.IndependentVertexDeletion

/-!
# The mesh stays connected after its eight free root ports are removed

The removed vertices are independent. Each has a retained neighbour path,
read from its original mesh star. Ambient paths can therefore bypass all
eight vertices at once. No colouring or extra path table is used.
-/

namespace FourColor.JunctionBoundaryConnectivity

open SimpleGraph AnnularCapData PortedSphereData OctahedralJunctionMesh
set_option backward.isDefEq.respectTransparency false

def graph : SimpleGraph V where
  Adj u v := v ∈ inner u
  symm := ⟨certified.innerSymm⟩
  loopless := ⟨certified.innerIrrefl⟩
instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∈ inner _))

def oddColumn (i : Fin 8) : Column := ⟨2*i.val+1,by omega⟩
def free (i : Fin 8) : V := ring 0 (oddColumn i)
def inside : Set V := {v | ∀ i : Fin 8, v ≠ free i}
instance : DecidablePred (· ∈ inside) := fun v => inferInstanceAs (Decidable (∀ i : Fin 8, v ≠ free i))

theorem ambient_connected : graph.Connected :=
  RankedGraphConnectivity.connected graph 0 OctahedralJunctionMesh.parent
    OctahedralJunctionMesh.rank certified.tree

theorem free_independent : ∀ i j : Fin 8, ¬graph.Adj (free i) (free j) := by decide +kernel
theorem neighbour_chain : ∀ u : V, u ∉ inside → (inner u).IsChain graph.Adj := by decide +kernel
theorem neighbour_nonempty : ∀ u : V, u ∉ inside → inner u ≠ [] := by decide +kernel
theorem gate_inside : ring 0 0 ∈ inside := by decide +kernel

noncomputable section

theorem removed_is_free (u : V) (removed : u ∉ inside) : ∃ i : Fin 8, u = free i := by
  classical
  by_contra missing
  exact removed (fun i same => missing ⟨i,same⟩)

theorem independent (u : V) (hu : u ∉ inside) (v : V) (hv : v ∉ inside) : ¬graph.Adj u v := by
  obtain ⟨i,rfl⟩ := removed_is_free u hu
  obtain ⟨j,rfl⟩ := removed_is_free v hv
  exact free_independent i j

theorem neighbour_kept (u : V) (removed : u ∉ inside) (v : V) (edge : graph.Adj u v) : v ∈ inside := by
  classical
  by_contra outside
  exact independent u removed v outside edge

def root (u : V) (removed : u ∉ inside) : {v : V // v ∈ inside ∧ graph.Adj u v} := by
  let v := (inner u).head (neighbour_nonempty u removed)
  have member : v ∈ inner u := List.head_mem _
  exact ⟨v,neighbour_kept u removed v member,member⟩

theorem neighbours (u : V) (removed : u ∉ inside) (v w : inside)
    (hv : graph.Adj u v.val) (hw : graph.Adj u w.val) : (graph.induce inside).Reachable v w :=
  IndependentVertexDeletion.list_reaches graph inside (inner u) (neighbour_chain u removed)
    (fun x edge => neighbour_kept u removed x edge) v.val w.val hv hw

theorem connected : (graph.induce inside).Connected :=
  IndependentVertexDeletion.connected graph inside root independent neighbours ambient_connected
    ⟨⟨ring 0 0,gate_inside⟩⟩

end
end FourColor.JunctionBoundaryConnectivity
