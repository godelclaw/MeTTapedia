import MettapediaFourColor.PortedSphereCap
import MettapediaFourColor.TernaryJunctionBoundary
import MettapediaFourColor.JunctionBoundaryConnectivity
import MettapediaFourColor.AlternatingCapCollapse

/-!
# The actual free boundary of every ternary cap

The root rotation only permutes the eight independent free vertices.
The geometric cap keeps the complete inserted child disks. None of the
statements in this module requires a colouring of any piece.
-/

namespace FourColor.TernaryCapGeometry

open SimpleGraph AnnularCapData PortedSphereData
open OctahedralJunctionSelection
set_option backward.isDefEq.respectTransparency false

abbrev Free := Fin 8
def rootIndex (mode : Bool) (i : Free) : Free :=
  BinaryBoundaryAnnulus.freeIndex
    (PortedSphereOpen.rootColumn (TernaryJunctionBoundary.turn mode) false
      (JunctionBoundaryConnectivity.oddColumn i))
theorem index_twice : ∀ mode : Bool, ∀ i : Free, rootIndex mode (rootIndex mode i) = i := by
  decide +kernel
theorem index_injective (mode : Bool) : Function.Injective (rootIndex mode) :=
  (show Function.Involutive (rootIndex mode) from index_twice mode).injective
theorem root_column : ∀ mode : Bool, ∀ i : Free,
    PortedSphereOpen.rootColumn (TernaryJunctionBoundary.turn mode) false
      (JunctionBoundaryConnectivity.oddColumn i) =
        JunctionBoundaryConnectivity.oddColumn (rootIndex mode i) := by decide +kernel
theorem odd_injective : Function.Injective JunctionBoundaryConnectivity.oddColumn := by
  decide +kernel

noncomputable section

variable (T : Fin 5 → AnnularCapData.Certified) (mode : Bool)

abbrev Source := PortedSphereCap.certified M T (TernaryJunctionBoundary.turn mode)
abbrev E := PortedSphereCap.index M T

def core (u : OctahedralJunctionMesh.V) : Fin (Source T mode).size := E T (.inl u)
def child (p : Fin 5) (v : Fin (T p).size) : Fin (Source T mode).size := E T (.inr ⟨p,v⟩)
def free (i : Free) : Fin (Source T mode).size := core T mode
  (OctahedralJunctionMesh.ring 0 (JunctionBoundaryConnectivity.oddColumn (rootIndex mode i)))

theorem core_injective : Function.Injective (core T mode) := by
  intro u v same
  exact Sum.inl.inj ((E T).injective same)
theorem free_injective : Function.Injective (free T mode) := by
  intro i j same
  have ring_same := core_injective T mode same
  have pair_same : ((0 : Port),JunctionBoundaryConnectivity.oddColumn (rootIndex mode i)) =
      (0,JunctionBoundaryConnectivity.oddColumn (rootIndex mode j)) := ring_injective M ring_same
  exact index_injective mode (odd_injective (congrArg Prod.snd pair_same))
def freeEmbedding : Free ↪ Fin (Source T mode).size := ⟨free T mode,free_injective T mode⟩

theorem core_edge (u v : OctahedralJunctionMesh.V) :
    (Source T mode).graph.Adj (core T mode u) (core T mode v) ↔
      JunctionBoundaryConnectivity.graph.Adj u v := by
  change (PortedSphereOpen.graph M T).Adj ((E T).symm (E T (.inl u)))
    ((E T).symm (E T (.inl v))) ↔ _
  simp only [Equiv.symm_apply_apply]
  rfl

theorem child_edge (p : Fin 5) (u v : Fin (T p).size) :
    (Source T mode).graph.Adj (child T mode p u) (child T mode p v) ↔ (T p).graph.Adj u v := by
  change (PortedSphereOpen.graph M T).Adj ((E T).symm (E T (.inr ⟨p,u⟩)))
    ((E T).symm (E T (.inr ⟨p,v⟩))) ↔ _
  simp only [Equiv.symm_apply_apply]
  exact PortedSphereAssembly.child_adj M (PortedSphereOpen.filled T) p.succ u v

theorem core_inside (u : OctahedralJunctionMesh.V) :
    core T mode u ∈ AlternatingCapCollapse.inside (freeEmbedding T mode) ↔
      u ∈ JunctionBoundaryConnectivity.inside := by
  constructor
  · intro retained i same
    apply retained (rootIndex mode i)
    apply congrArg (core T mode)
    simpa only [free,index_twice,JunctionBoundaryConnectivity.free] using same
  · intro retained i same
    exact retained (rootIndex mode i) (core_injective T mode same)

theorem child_inside (p : Fin 5) (v : Fin (T p).size) :
    child T mode p v ∈ AlternatingCapCollapse.inside (freeEmbedding T mode) := by
  intro i same
  have impossible := (E T).injective same
  cases impossible

theorem attach_core (side : Bool) (u : OctahedralJunctionMesh.V) (c : Column) :
    (Source T mode).attach side (core T mode u) c ↔
      u = OctahedralJunctionMesh.ring 0
        (PortedSphereOpen.rootColumn (TernaryJunctionBoundary.turn mode) side c+15) ∨
      u = OctahedralJunctionMesh.ring 0
        (PortedSphereOpen.rootColumn (TernaryJunctionBoundary.turn mode) side c) := by
  change PortedSphereOpen.attach M T (TernaryJunctionBoundary.turn mode) side
    ((E T).symm (E T (.inl u))) c ↔ _
  rw [Equiv.symm_apply_apply]
  change PortedSphereOpen.attach M T (TernaryJunctionBoundary.turn mode) side (.inl u) c ↔
    u = M.ring 0
      (PortedSphereOpen.rootColumn (TernaryJunctionBoundary.turn mode) side c+15) ∨
    u = M.ring 0
      (PortedSphereOpen.rootColumn (TernaryJunctionBoundary.turn mode) side c)
  simpa only [PortedSphereOpen.boundary,Sum.inl.injEq] using
    (PortedSphereOpen.boundary_adjacent M T (TernaryJunctionBoundary.turn mode) side (.inl u) c).symm

theorem free_port_arithmetic : ∀ mode side : Bool, ∀ i : Free, ∀ c : Column,
    (JunctionBoundaryConnectivity.oddColumn (rootIndex mode i) =
      PortedSphereOpen.rootColumn (TernaryJunctionBoundary.turn mode) side c+15 ∨
     JunctionBoundaryConnectivity.oddColumn (rootIndex mode i) =
      PortedSphereOpen.rootColumn (TernaryJunctionBoundary.turn mode) side c) ↔
        BinaryBoundaryAnnulus.freeIndex c = AlternatingCapCollapse.shifted side i := by
  decide +kernel

theorem free_attach (side : Bool) (i : Free) (c : Column) :
    (Source T mode).attach side (free T mode i) c ↔
      BinaryBoundaryAnnulus.freeIndex c = AlternatingCapCollapse.shifted side i := by
  rw [free,attach_core]
  have same (a b : Column) :
      OctahedralJunctionMesh.ring 0 a = OctahedralJunctionMesh.ring 0 b ↔ a=b := by
    constructor
    · intro h
      have pair : ((0 : Port),a) = (0,b) := ring_injective M h
      exact congrArg Prod.snd pair
    · exact congrArg (OctahedralJunctionMesh.ring 0)
  simp only [same]
  exact free_port_arithmetic mode side i c

theorem no_free_edges (i j : Free) :
    ¬(Source T mode).graph.Adj (free T mode i) (free T mode j) := by
  rw [free,free,core_edge]
  exact JunctionBoundaryConnectivity.free_independent _ _

end
end FourColor.TernaryCapGeometry
