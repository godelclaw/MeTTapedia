import MettapediaFourColor.TernaryCapGeometry
import MettapediaFourColor.CappedAnnulusNativeRepair

/-!
# A native connected contraction for every ternary disk

The root free vertices stay distinct. The retained mesh is connected, and
every inserted disk joins it through its original gate. This supplies the
single contraction fibre for arbitrarily large branching disks.
-/

namespace FourColor.TernaryCapContraction

open SimpleGraph AnnularCapData PortedSphereData
open OctahedralJunctionSelection TernaryCapGeometry
set_option backward.isDefEq.respectTransparency false

def before (mode : Bool) (i : Free) : Column :=
  JunctionBoundaryConnectivity.oddColumn (rootIndex mode i)+15

theorem neighbour_inside : ∀ mode : Bool, ∀ i : Free,
    OctahedralJunctionMesh.ring 0 (before mode i) ∈
      JunctionBoundaryConnectivity.inside := by decide +kernel
theorem neighbour_edge : ∀ mode : Bool, ∀ i : Free,
    JunctionBoundaryConnectivity.graph.Adj
      (OctahedralJunctionMesh.ring 0
        (JunctionBoundaryConnectivity.oddColumn (rootIndex mode i)))
      (OctahedralJunctionMesh.ring 0 (before mode i)) := by decide +kernel
theorem boundary_kept : ∀ mode side : Bool, ∀ c : Column,
    OctahedralJunctionMesh.ring 0
        (PortedSphereOpen.rootColumn (TernaryJunctionBoundary.turn mode) side c+15) ∈
          JunctionBoundaryConnectivity.inside ∨
      OctahedralJunctionMesh.ring 0
        (PortedSphereOpen.rootColumn (TernaryJunctionBoundary.turn mode) side c) ∈
          JunctionBoundaryConnectivity.inside := by decide +kernel
theorem gate_kept : ∀ mode : Bool,
    OctahedralJunctionMesh.ring 0 (TernaryJunctionBoundary.turn mode) ∈
      JunctionBoundaryConnectivity.inside := by decide +kernel
theorem internal_edge : JunctionBoundaryConnectivity.graph.Adj 1 17 ∧
    (1 : OctahedralJunctionMesh.V) ∈ JunctionBoundaryConnectivity.inside ∧
    (17 : OctahedralJunctionMesh.V) ∈ JunctionBoundaryConnectivity.inside := by decide +kernel

theorem other_ring_kept (p : Fin 5) (c : Column) :
    OctahedralJunctionMesh.ring p.succ c ∈ JunctionBoundaryConnectivity.inside := by
  intro i same
  have pair : (p.succ,c) = ((0 : Port),JunctionBoundaryConnectivity.oddColumn i) :=
    ring_injective M same
  exact Fin.succ_ne_zero p (congrArg Prod.fst pair)

noncomputable section

variable (T : Fin 5 → AnnularCapData.Certified) (mode : Bool)

abbrev Inside := AlternatingCapCollapse.inside (freeEmbedding T mode)

def coreHom : JunctionBoundaryConnectivity.graph.induce
    JunctionBoundaryConnectivity.inside →g (Source T mode).graph.induce (Inside T mode) where
  toFun := fun u => ⟨core T mode u.val,(core_inside T mode u.val).mpr u.property⟩
  map_rel' := fun edge => (core_edge T mode _ _).mpr edge

def childHom (p : Fin 5) : (T p).graph →g (Source T mode).graph.induce (Inside T mode) where
  toFun := fun v => ⟨child T mode p v,child_inside T mode p v⟩
  map_rel' := fun edge => (child_edge T mode p _ _).mpr edge

def root : Inside T mode :=
  coreHom T mode ⟨OctahedralJunctionMesh.ring 0 0,JunctionBoundaryConnectivity.gate_inside⟩

theorem core_reaches (u : OctahedralJunctionMesh.V)
    (kept : u ∈ JunctionBoundaryConnectivity.inside) :
    ((Source T mode).graph.induce (Inside T mode)).Reachable
      ⟨core T mode u,(core_inside T mode u).mpr kept⟩ (root T mode) :=
  (JunctionBoundaryConnectivity.connected.preconnected ⟨u,kept⟩
    ⟨OctahedralJunctionMesh.ring 0 0,JunctionBoundaryConnectivity.gate_inside⟩).map
      (coreHom T mode)

theorem child_reaches (p : Fin 5) (v : Fin (T p).size) :
    ((Source T mode).graph.induce (Inside T mode)).Reachable
      ⟨child T mode p v,child_inside T mode p v⟩ (root T mode) := by
  have connected := RankedGraphConnectivity.connected (T p).graph (T p).gate
    (T p).parent (T p).rank (T p).tree
  have first := (connected.preconnected v (T p).gate).map (childHom T mode p)
  have cross : ((Source T mode).graph.induce (Inside T mode)).Adj
      (childHom T mode p (T p).gate)
      (coreHom T mode ⟨OctahedralJunctionMesh.ring p.succ 0,other_ring_kept p 0⟩) := by
    change (PortedSphereOpen.graph M T).Adj
      ((E T).symm (E T (.inr ⟨p,(T p).gate⟩)))
      ((E T).symm (E T (.inl (M.ring p.succ 0))))
    simp only [Equiv.symm_apply_apply]
    exact ⟨0,rfl,(T p).gateAttached false⟩
  exact first.trans (cross.reachable.trans
    (core_reaches T mode (OctahedralJunctionMesh.ring p.succ 0) (other_ring_kept p 0)))

theorem reaches_root (v : Inside T mode) :
    ((Source T mode).graph.induce (Inside T mode)).Reachable v (root T mode) := by
  rcases v with ⟨v,kept⟩
  obtain ⟨u,rfl⟩ := (E T).surjective v
  rcases u with u | ⟨p,v⟩
  · exact core_reaches T mode u ((core_inside T mode u).mp kept)
  · exact child_reaches T mode p v

theorem connected : ((Source T mode).graph.induce (Inside T mode)).Connected := by
  let : Nonempty (Inside T mode) := ⟨root T mode⟩
  exact ⟨fun u v => (reaches_root T mode u).trans (reaches_root T mode v).symm⟩

def data : AlternatingCapCollapse.Data (Source T mode) where
  free := freeEmbedding T mode
  neighbour := fun i => core T mode (OctahedralJunctionMesh.ring 0 (before mode i))
  neighbourInside := fun i => (core_inside T mode _).mpr (neighbour_inside mode i)
  neighbourEdge := fun i => (core_edge T mode _ _).mpr (neighbour_edge mode i)
  noFreeEdges := no_free_edges T mode
  freeAttach := free_attach T mode
  rigidAttach := by
    intro side c
    rcases boundary_kept mode side c with first | second
    · exact ⟨core T mode _,(core_inside T mode _).mpr first,
        (attach_core T mode side _ c).mpr (Or.inl rfl)⟩
    · exact ⟨core T mode _,(core_inside T mode _).mpr second,
        (attach_core T mode side _ c).mpr (Or.inr rfl)⟩
  connected := connected T mode
  gateInside := (core_inside T mode _).mpr (gate_kept mode)

def projection := (data T mode).projection
def cluster := (data T mode).clusterData

theorem contraction_edge : ∃ u v : Fin (Source T mode).size,
    u ∈ (cluster T mode).cluster ∧ v ∈ (cluster T mode).cluster ∧
      (Source T mode).graph.Adj u v :=
  ⟨core T mode 1,core T mode 17,(core_inside T mode _).mpr internal_edge.2.1,
    (core_inside T mode _).mpr internal_edge.2.2,(core_edge T mode _ _).mpr internal_edge.1⟩

end
end FourColor.TernaryCapContraction
